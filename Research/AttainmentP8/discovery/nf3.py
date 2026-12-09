"""Discovery tool (NOT part of any proof; float prototype): RADIAL second-order leaf near MS.

Every contact function is expanded at the optimum x0 (not at the box centre):
  g_k(x0+d) >= R^2 + J_k.d + 1/2 d^T H_k d - (K_k/6) |d_{S_k}|^3        (K_k: sup 3rd-derivative norm)
so for any nu in the simplex, covrad^2 - R^2 >= m_nu(d) and a box is excluded if min_box m_nu > 0.
The cubic loss scales with the distance to x0, not with the box width, so boxes may be as large
as their distance to x0.  Candidates nu: KKT mu* (combined tensor bound K_E), LP nu (sharp linear
growth), and mixtures.  Corner contacts are exact quadratics (K = 0).

usage: python3 -I -u nf3.py <outer half-width> <accept half-width> <maxnodes> [Kpad]
"""
import sys, os, time, json
import numpy as np
from scipy.optimize import minimize, linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf2
LB = nf2.LB
x0 = LB.MS.ravel(); R2 = LB.R ** 2
NC = len(nf2.CON)
# contacts: 4 corners (owner o, corner point) + the 10 moving contacts of nf2
CORN = [(0, (0., 0.)), (1, (1., 0.)), (2, (0., 1.)), (3, (1., 1.))]
J = np.zeros((14, 16)); Hk = np.zeros((14, 16, 16)); S = []
for i, (o, p) in enumerate(CORN):
    J[i, 2 * o] = 2 * (x0[2 * o] - p[0]); J[i, 2 * o + 1] = 2 * (x0[2 * o + 1] - p[1])
    Hk[i, 2 * o, 2 * o] = Hk[i, 2 * o + 1, 2 * o + 1] = 2.0; S.append([2 * o, 2 * o + 1])
for k, idx in enumerate(nf2.IDX):
    g, g1, g2, _ = nf2.con_eval(k, x0[idx])
    J[4 + k, idx] = g1; Hk[4 + k][np.ix_(idx, idx)] = g2; S.append(idx)
MUS = np.r_[np.zeros(4), nf2.MU]
HS = np.einsum('k,kij->ij', MUS, Hk)
print('check: |sum mu J| = %.2e, eig(H*) min %.4f' % (np.abs(MUS @ J).max(), np.linalg.eigvalsh(HS)[0]))


def opnorm3(T3, starts=12, rng=np.random.default_rng(5)):
    n = T3.shape[0]
    def f(u):
        nu = np.linalg.norm(u); v = u / nu
        val = np.einsum('ijk,i,j,k', T3, v, v, v); gv = 3 * np.einsum('ijk,j,k->i', T3, v, v)
        return -val, -(gv - (gv @ v) * v) / nu
    best = 0
    for _ in range(starts):
        r = minimize(f, rng.standard_normal(n), jac=True, method='BFGS'); best = max(best, -r.fun)
    return best


def third_bounds(a, npts=40, rng=np.random.default_rng(9)):
    """sampled sup over the cube x0 +- a of per-contact Euclidean operator norms, and of the mu* tensor"""
    Kk = np.zeros(14); KE = 0.0
    pts = [x0 + rng.uniform(-a, a, 16) for _ in range(npts)] + [x0 + a * rng.choice([-1, 1], 16) for _ in range(npts)]
    for x in pts:
        TT = np.zeros((16, 16, 16))
        for k, idx in enumerate(nf2.IDX):
            t3 = nf2.con_third(k, x[idx]); Kk[4 + k] = max(Kk[4 + k], opnorm3(t3, starts=4))
            TT[np.ix_(idx, idx, idx)] += nf2.MU[k] * t3
        KE = max(KE, opnorm3(TT, starts=6))
    return Kk, KE


def box_min_quad(lin, Hq, lo, hi):
    """lower bound of min over [lo,hi] of lin.d + 1/2 d^T Hq d (PSD shift + convexity correction)"""
    lmin = np.linalg.eigvalsh(Hq)[0]; s = max(0.0, -lmin + 1e-12)
    Hs = Hq + s * np.eye(16)
    q = lambda d: lin @ d + 0.5 * d @ Hs @ d
    qg = lambda d: lin + Hs @ d
    d0 = np.clip(np.zeros(16), lo, hi)
    r = minimize(q, d0, jac=qg, method='L-BFGS-B', bounds=list(zip(lo, hi)), options={'maxiter': 300, 'ftol': 1e-16, 'gtol': 1e-15})
    ds = r.x; gs = qg(ds)
    val = q(ds) + np.minimum(gs * (lo - ds), gs * (hi - ds)).sum()
    return val - 0.5 * s * np.maximum(lo ** 2, hi ** 2).sum()


def radial_leaf(lo, hi, Kk, KE, pad):
    """lo, hi: box in delta-coordinates (relative to x0). returns (best lower bound on covrad^2 - R^2, tag)"""
    m2 = np.maximum(lo ** 2, hi ** 2)
    rho = np.sqrt(m2.sum())
    rk = np.array([np.sqrt(m2[s_].sum()) for s_ in S])
    best = -np.inf; tag = None
    # (1) KKT multipliers with the combined tensor bound
    v = box_min_quad(np.zeros(16), HS, lo, hi) - pad * KE / 6 * rho ** 3
    if v > best: best, tag = v, 'kkt'
    if best > 0: return best, tag
    # (2) LP multipliers maximizing the box-min of the linear part minus the cubic loss
    #     max_nu sum_i min(c_i lo_i, c_i hi_i) - sum_k nu_k L_k, c = J^T nu  (variables nu (14), t (16))
    Lk = pad * Kk / 6 * rk ** 3 + 0.5 * np.array([max(0.0, -np.linalg.eigvalsh(Hk[k])[0]) for k in range(14)]) * rk ** 2
    # t_i <= c_i lo_i, t_i <= c_i hi_i ; maximize sum t - nu.Lk
    A = []; bv = []
    for i in range(16):
        for e in (lo[i], hi[i]):
            row = np.zeros(30); row[:14] = -J[:, i] * e; row[14 + i] = 1; A.append(row); bv.append(0)
    res = linprog(np.r_[Lk, -np.ones(16)], A_ub=np.array(A), b_ub=bv, A_eq=np.r_[np.ones(14), np.zeros(16)][None], b_eq=[1],
                  bounds=[(0, None)] * 14 + [(None, None)] * 16, method='highs')
    if res.status == 0:
        nu = res.x[:14]
        for t in (1.0, 0.75, 0.5, 0.25):
            w = t * nu + (1 - t) * MUS
            Hw = np.einsum('k,kij->ij', w, Hk)
            lossw = pad * (w * Kk / 6 * rk ** 3).sum() if t == 1.0 else min(pad * (w * Kk / 6 * rk ** 3).sum(),
                    pad * (t * (nu * Kk / 6 * rk ** 3).sum() + (1 - t) * KE / 6 * rho ** 3))
            v = box_min_quad(J.T @ w, Hw, lo, hi) - lossw
            if v > best: best, tag = v, 'lp%.2f' % t
            if best > 0: break
    return best, tag


def witness_ok(lo, hi):
    c = x0 + (lo + hi) / 2; w = (hi - lo) / 2
    for k, ((tp, fac), idx) in enumerate(zip(nf2.CON, nf2.IDX)):
        g, g1, g2, vv, jv = nf2.con_eval(k, c[idx], jac=True)
        wl = w[idx]; wn = np.linalg.norm(wl)
        vr = np.abs(jv) @ wl * 1.1 + 25 * wn * wn
        if tp != 'C': vr[0 if tp in 'LR' else 1] = 0.0
        if (vv - vr).min() < 0 or (vv + vr).max() > 1: return False
        ghi = g + np.abs(g1) @ wl * 1.1 + 0.5 * np.abs(g2).sum() * wn * wn * 1.5
        F = c.reshape(8, 2)
        for q in range(8):
            if q in fac: continue
            gapv = np.maximum(0, np.abs(vv - F[q]) - vr - w[2 * q:2 * q + 2])
            if gapv @ gapv <= ghi: return False
    return True


def bb(a, ha, maxnodes, Kk, KE, pad, tlim=1e18):
    st = {'nodes': 0, 'acc': 0, 'excl': 0, 'wfail': 0}; tags = {}
    stack = [(-np.full(16, a), np.full(16, a))]; lv0 = 16 * np.log(2 * a); done = 0.0; t0 = time.time()
    while stack:
        lo, hi = stack.pop(); st['nodes'] += 1
        if st['nodes'] > maxnodes or time.time() - t0 > tlim:
            st['ABORT'] = 1; st['open'] = len(stack) + 1; break
        frac = np.exp(np.log(hi - lo).sum() - lv0)
        if np.all(lo >= -ha) and np.all(hi <= ha):
            st['acc'] += 1; done += frac; continue
        inside0 = np.all(lo < 0) and np.all(hi > 0)
        if not inside0:
            v, tag = radial_leaf(lo, hi, Kk, KE, pad)
            if v > 0:
                if witness_ok(lo, hi):
                    st['excl'] += 1; tags[tag] = tags.get(tag, 0) + 1; done += frac; continue
                st['wfail'] += 1
        cand = [(hi[i] - lo[i], i, v_) for i in range(16) for v_ in (-ha, ha) if lo[i] < v_ < hi[i]]
        if cand and np.all(hi > -ha) and np.all(lo < ha):
            _, q, mid = max(cand)
        else:
            q = int(np.argmax(hi - lo)); mid = (lo[q] + hi[q]) / 2
        h1 = hi.copy(); h1[q] = mid; l2 = lo.copy(); l2[q] = mid
        stack.append((l2, hi)); stack.append((lo, h1))
        if st['nodes'] % 5000 == 0:
            print(st, tags, 'resolved %.5f open %d t %d' % (done, len(stack), time.time() - t0)); sys.stdout.flush()
    st['resolved'] = done; st['sec'] = round(time.time() - t0, 1); st['tags'] = tags
    return st


if __name__ == '__main__':
    a = float(sys.argv[1]); ha = float(sys.argv[2]); mx = int(sys.argv[3]); pad = float(sys.argv[4]) if len(sys.argv) > 4 else 1.25
    tlim = float(sys.argv[5]) if len(sys.argv) > 5 else 1e18
    t0 = time.time(); Kk, KE = third_bounds(a)
    print('third-derivative bounds on cube %.4f (sampled): per-contact %s, combined mu* K_E %.2f  (%.0fs)' % (a, np.round(Kk, 1), KE, time.time() - t0))
    print('outer %.4f accept %.4f pad %.2f' % (a, ha, pad))
    print(bb(a, ha, mx, Kk, KE, pad, tlim))


# ---- pointwise-coupled KKT radial leaf (used by hybrid8 'nfr') -------------------------------------
# phi(x0+d) - R^2 >= 1/2 |d|_H^2 (1 - PAD*K_H*r/3) with r = max_box |d|_H, K_H = sampled sup of the
# H-normalized third derivative over the sup-cube KCUBE; valid for boxes inside KCUBE with r < 3/(PAD K_H).
KCUBE = 0.02
KH_SUP = 50.75        # nearfield8b.py, sup over 60 sampled points of the 0.02-cube (probe_data/nearfield_cubes.json)
PAD = 1.25
AH = np.abs(HS)


def kkt_radial(mlo, mhi):
    lo = mlo - x0; hi = mhi - x0
    if np.all(lo <= 0) and np.all(hi >= 0):
        return False                       # contains the optimum
    if max(-lo.min(), hi.max()) > KCUBE:
        return False
    m = np.maximum(np.abs(lo), np.abs(hi))
    r = np.sqrt(m @ AH @ m)
    if PAD * KH_SUP * r / 3 >= 1:
        return False
    return witness_ok(lo, hi)


# ---- pointwise-coupled radial leaf with LP multipliers (hybrid8 'nfr' second stage) -----------------
# g_k(x0+d) - R^2 >= J_k.d + 1/2 d^T (H_k - PAD K_k r_k/3 P_{S_k}) d   (|d_S|^3 <= r_k |d_S|^2, r_k = max_box |d_S|)
RADMAX = 0.05
RADIAL_LP = False
_KK = None


def _kk():
    global _KK
    if _KK is None:
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'probe_data', 'nf3_Kk_0.05.json')
        if os.path.exists(p):
            _KK = np.array(json.load(open(p))['Kk'])
        else:
            Kk, KE = third_bounds(RADMAX, npts=30)
            json.dump({'Kk': Kk.tolist(), 'KE': KE}, open(p, 'w')); _KK = Kk
    return _KK


def legit_contacts(lo, hi):
    """per-contact witness legitimacy over the box (delta coords); corners always usable near MS"""
    c = x0 + (lo + hi) / 2; w = (hi - lo) / 2; F = c.reshape(8, 2); ok = np.ones(14, bool)
    for k, ((tp, fac), idx) in enumerate(zip(nf2.CON, nf2.IDX)):
        g, g1, g2, vv, jv = nf2.con_eval(k, c[idx], jac=True)
        wl = w[idx]; wn = np.linalg.norm(wl)
        vr = np.abs(jv) @ wl * 1.1 + 25 * wn * wn
        if tp != 'C': vr[0 if tp in 'LR' else 1] = 0.0
        if (vv - vr).min() < 0 or (vv + vr).max() > 1:
            ok[4 + k] = False; continue
        ghi = g + np.abs(g1) @ wl * 1.1 + 0.5 * np.abs(g2).sum() * wn * wn * 1.5
        for q in range(8):
            if q in fac: continue
            gapv = np.maximum(0, np.abs(vv - F[q]) - vr - w[2 * q:2 * q + 2])
            if gapv @ gapv <= ghi:
                ok[4 + k] = False; break
    for i, (o, p) in enumerate(CORN):      # corner: owner o must be nearest to the corner
        po = np.array(p); go = np.maximum(0, np.abs(po - F[o]) + w[2 * o:2 * o + 2]); ghi = go @ go
        for q in range(8):
            if q == o: continue
            gapv = np.maximum(0, np.abs(po - F[q]) - w[2 * q:2 * q + 2])
            if gapv @ gapv <= ghi:
                ok[i] = False; break
    return ok


def radial_lp(mlo, mhi):
    lo = mlo - x0; hi = mhi - x0
    if np.all(lo <= 0) and np.all(hi >= 0):
        return False
    if max(-lo.min(), hi.max()) > RADMAX:
        return False
    Kk = _kk(); ok = legit_contacts(lo, hi)
    m2 = np.maximum(lo ** 2, hi ** 2)
    rk = np.array([np.sqrt(m2[s_].sum()) for s_ in S])
    Dk = np.zeros((14, 16))
    for k in range(14):
        Dk[k, S[k]] = PAD * Kk[k] * rk[k] / 3
    # LP on the linear part over legitimate contacts, penalizing the coupled cubic term at the box's far corner
    pen = 0.5 * (Dk * m2).sum(1)
    A = []; bv = []
    for i in range(16):
        for e in (lo[i], hi[i]):
            row = np.zeros(30); row[:14] = -J[:, i] * e; row[14 + i] = 1; A.append(row); bv.append(0)
    bnds = [(0, None) if ok[k] else (0, 0) for k in range(14)] + [(None, None)] * 16
    res = linprog(np.r_[pen, -np.ones(16)], A_ub=np.array(A), b_ub=bv, A_eq=np.r_[np.ones(14), np.zeros(16)][None], b_eq=[1],
                  bounds=bnds, method='highs')
    cands = []
    if res.status == 0:
        cands.append(res.x[:14])
    if ok.all():
        cands.append(MUS.copy())
    for nu in list(cands):
        for t in (0.5, 0.25):
            if ok.all() and res.status == 0:
                cands.append(t * res.x[:14] + (1 - t) * MUS)
    for nu in cands:
        Hq = np.einsum('k,kij->ij', nu, Hk) - np.diag(nu @ Dk)
        if box_min_quad(J.T @ nu, Hq, lo, hi) > 0:
            return True
    return False
