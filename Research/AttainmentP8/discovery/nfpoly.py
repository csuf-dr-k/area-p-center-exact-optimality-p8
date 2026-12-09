"""Discovery tool (NOT part of any proof; untrusted): polynomial-witness form of the near-field radial leaf.

Idea (Lean-friendly replacement of the Q*-based radial leaf of loc8r.cpp):
  * each moving contact k gets a POLYNOMIAL witness p_k(d) (degree 3 in d = F - x0), the third-order
    Taylor polynomial at x0 of the exact witness v_k (edge point / circumcentre), rounded to dyadics;
  * if the square is covered at radius r, p_k(d) is covered by some facility; the non-defining facilities
    are far (checked over the near-field cube), so min over the defining facilities m of
    f_{k,m}(d) = |p_k(d) - F_m|^2 is <= r^2;
  * min_m f_{k,m} >= f_{k,o} - sum_{m != o} |E_{k,m}|,  E_{k,m} = f_{k,o} - f_{k,m} (degree 4, tiny);
  * f_{k,o} = sum_c (a_c + l_c + q_c + t_c)^2 >= sum_c [a^2 + 2al + l^2 + 2aq + 2lq + 2at + 2lt]
    (the dropped part is (q_c + t_c)^2 >= 0);
  * Phi(d) = sum_k mu_k (f_{k,o} - L^2) >= c0 + lin.d + 1/2 d^T H d + C(d) - Rem(d);
  * cubic: |C(d)| <= (K/6)|u|^3 with u = X^{-1} d, X^T H X >= (1 - eps) I (global certificate);
  * per box: kappa = K umax / (3 (1 - eps)), QP lower bound of c0 + lin.d + 1/2 (1 - kappa) d^T H d - Rem.

usage: python3 -I nfpoly.py CONSTS [qdump.txt]
"""
import sys, math
from fractions import Fraction as Fr
import numpy as np, time, functools
print = functools.partial(print, flush=True)

CONT = ['L', 'R', 'L', 'R', 'B', 'B', 'T', 'T', 'C', 'C']
CONF = [[0, 4], [1, 5], [2, 4], [3, 5], [0, 6], [1, 6], [2, 7], [3, 7], [4, 6, 7], [5, 6, 7]]
N = 16
import os
RULE = os.environ.get('NFRULE', 'dstar')
MXMODE = os.environ.get('NFMX', 'pair')
MXG = float(os.environ.get('NFCUBE', '0.02'))
LTHR = os.environ.get('NFL')


def load(fn):
    M = {}; f = open(fn).read().split(); i = 0
    while i < len(f):
        name = f[i]; n = int(f[i + 1]); M[name] = [float(x) for x in f[i + 2:i + 2 + n]]; i += 2 + n
    return M


# ---------------------------------------------------------------- truncated power series (exact)
class TS:
    D = 3

    def __init__(self, nv, c=None):
        self.nv = nv; self.c = dict(c) if c else {}

    @staticmethod
    def const(nv, a): return TS(nv, {(0,) * nv: Fr(a)})

    @staticmethod
    def var(nv, i, a):
        e = [0] * nv; e[i] = 1
        return TS(nv, {(0,) * nv: Fr(a), tuple(e): Fr(1)})

    def __add__(s, o):
        o = o if isinstance(o, TS) else TS.const(s.nv, o)
        r = dict(s.c)
        for k, v in o.c.items(): r[k] = r.get(k, 0) + v
        return TS(s.nv, r)

    __radd__ = __add__

    def __neg__(s): return TS(s.nv, {k: -v for k, v in s.c.items()})

    def __sub__(s, o): return s + (-(o if isinstance(o, TS) else TS.const(s.nv, o)))

    def __rsub__(s, o): return (-s) + o

    def __mul__(s, o):
        if not isinstance(o, TS): return TS(s.nv, {k: v * Fr(o) for k, v in s.c.items()})
        r = {}
        for k1, v1 in s.c.items():
            d1 = sum(k1)
            for k2, v2 in o.c.items():
                if d1 + sum(k2) > TS.D: continue
                k = tuple(a + b for a, b in zip(k1, k2)); r[k] = r.get(k, 0) + v1 * v2
        return TS(s.nv, r)

    __rmul__ = __mul__

    def inv(s):
        z = (0,) * s.nv; a = s.c[z]; h = s - a; hn = h * Fr(-1, 1) * (1 / a)
        r = TS.const(s.nv, 1); pw = TS.const(s.nv, 1)
        for _ in range(TS.D): pw = pw * hn; r = r + pw
        return r * (1 / a)

    def __truediv__(s, o): return s * o.inv()


def witness_series(k, x0loc):
    """exact third-order Taylor series of the witness (vx, vy) of contact k at x0 (local variables)."""
    t = CONT[k]; nv = len(x0loc)
    z = [TS.var(nv, i, x0loc[i]) for i in range(nv)]
    if t != 'C':
        px, py, qx, qy = z
        if t in 'LR':
            X = 0 if t == 'L' else 1
            vx = TS.const(nv, X); vy = ((qx - X) * (qx - X) + qy * qy - (px - X) * (px - X) - py * py) / (2 * (qy - py))
        else:
            Y = 0 if t == 'B' else 1
            vy = TS.const(nv, Y); vx = ((qy - Y) * (qy - Y) + qx * qx - (py - Y) * (py - Y) - px * px) / (2 * (qx - px))
    else:
        px, py, qx, qy, rx, ry = z
        m11 = 2 * (qx - px); m12 = 2 * (qy - py); m21 = 2 * (rx - px); m22 = 2 * (ry - py)
        r1 = qx * qx + qy * qy - px * px - py * py; r2 = rx * rx + ry * ry - px * px - py * py
        det = m11 * m22 - m12 * m21
        vx = (r1 * m22 - r2 * m12) / det; vy = (m11 * r2 - m21 * r1) / det
    return vx, vy


# ---------------------------------------------------------------- full polynomials over 16 variables (exact)
def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2)); r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def padd(a, b, s=1):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v != 0}


def ts_to_poly(ts, gidx, rnd=None):
    """local truncated series -> polynomial over global variable indices (monomial = sorted index tuple)."""
    p = {}
    for e, v in ts.c.items():
        mono = []
        for a, n in enumerate(e): mono += [gidx[a]] * n
        if rnd is not None: v = Fr(round(v * rnd), rnd)
        if v != 0: p[tuple(sorted(mono))] = v
    return p


def deg_part(p, d): return {k: v for k, v in p.items() if len(k) == d}


def main():
    M = load(sys.argv[1])
    L = M['L'][0]
    Lq = Fr(LTHR) if LTHR else Fr(L)
    print('threshold', Lq, float(Lq))
    x0 = [Fr(v) for v in M['X0']]
    mu = [Fr(v) for v in M['MUS']]
    RND = 2 ** 64
    contacts = []
    for k in range(10):
        fac = CONF[k]; gidx = []
        for f in fac: gidx += [2 * f, 2 * f + 1]
        vx, vy = witness_series(k, [x0[i] for i in gidx])
        px = ts_to_poly(vx, gidx, RND); py = ts_to_poly(vy, gidx, RND)
        contacts.append((k, fac, px, py))
    # f_{k,m} = |p - F_m|^2 as full polynomials; F_m = x0_m + d_m
    Phi = {}; Rem4 = []; Elist = []
    lowparts = {}
    for (k, fac, px, py) in contacts:
        w = mu[4 + k]
        fs = {}
        for m in fac:
            ex = padd(px, {(): x0[2 * m], (2 * m,): Fr(1)}, -1)
            ey = padd(py, {(): x0[2 * m + 1], (2 * m + 1,): Fr(1)}, -1)
            fs[m] = (ex, ey, padd(pmul(ex, ex), pmul(ey, ey)))
        o = fac[0]
        ex, ey, fo = fs[o]
        # structured lower bound: drop (q + t)^2 per component
        lb = {}
        for e in (ex, ey):
            a = deg_part(e, 0); l = deg_part(e, 1); q = deg_part(e, 2); t = deg_part(e, 3)
            for part in (pmul(a, a), pmul(a, l), pmul(a, l), pmul(l, l), pmul(a, q), pmul(a, q), pmul(l, q), pmul(l, q),
                         pmul(a, t), pmul(a, t), pmul(l, t), pmul(l, t)):
                lb = padd(lb, part)
        for kk, v in lb.items():
            if len(kk) <= 3: Phi[kk] = Phi.get(kk, 0) + w * v
        Rem4.append((w, {kk: v for kk, v in lb.items() if len(kk) >= 4}))
        for m in fac[1:]:
            E = padd(fo, fs[m][2], -1)
            Elist.append((w, E))
        Phi[()] = Phi.get((), 0) - w * Lq * Lq
    c0 = Phi.get((), 0)
    lin = np.zeros(N); Hs = np.zeros((N, N)); T = np.zeros((N, N, N))
    for kk, v in Phi.items():
        if len(kk) == 1: lin[kk[0]] += float(v)
        elif len(kk) == 2:
            i, j = kk
            if i == j: Hs[i, i] += 2 * float(v)
            else: Hs[i, j] += float(v); Hs[j, i] += float(v)
        elif len(kk) == 3:
            import itertools
            perms = set(itertools.permutations(kk))
            for pp in perms: T[pp] += 6 * float(v) / len(perms)
    print('c0 = %.3e   |lin|_inf = %.3e' % (float(c0), np.abs(lin).max()))
    J = np.array(M['J']).reshape(14, N); HK = np.array(M['HK']).reshape(14, N, N); MUS = np.array(M['MUS'])
    Href = np.einsum('k,kij->ij', MUS, HK); linref = MUS @ J
    print('max|H - Href| = %.3e  (|H| max %.3f)   max|lin - linref| = %.3e' % (np.abs(Hs - Href).max(), np.abs(Href).max(), np.abs(lin - linref).max()))
    ev = np.linalg.eigvalsh(Hs); print('eig(H): min %.4f max %.4f' % (ev[0], ev[-1]))
    # E low-order residuals and orders
    for d in range(7):
        s = sum(float(abs(v)) for (w, E) in Elist for kk, v in E.items() if len(kk) == d)
        if s: print('E order %d: sum|coef| %.3e' % (d, s))
    s4 = sum(float(abs(v)) for (w, R) in Rem4 for kk, v in R.items()); print('Rem4 sum|coef| %.3e' % s4)
    # spectral cubic bound (float, as loc8r cubic_hbound part 0)
    Lc = np.linalg.cholesky(Hs); X = np.linalg.inv(Lc).T
    Tt = np.einsum('ijl,ia,jb,lc->abc', T, X, X, X)
    Mu = Tt.reshape(N, N * N); K0 = math.sqrt(np.linalg.eigvalsh(Mu @ Mu.T)[-1])
    print('K0 (spectral, float) = %.3f' % K0)
    RC = float(os.environ.get('NFCUBE', '0.02'))
    mC = [RC] * 16
    worst_far = 1e9; worst_in = 1e9
    for (k, fac, px, py) in contacts:
        # range of each witness component over the cube
        rng = []
        for p in (px, py):
            a = float(p.get((), 0)); rad = sum(abs(float(v)) * RC ** len(kk) for kk, v in p.items() if len(kk) > 0)
            rng.append((a - rad, a + rad))
        worst_in = min(worst_in, rng[0][0], rng[1][0], 1 - rng[0][1], 1 - rng[1][1]) if CONT[k] == 'C' else min(worst_in,
            *( [rng[1][0], 1 - rng[1][1]] if CONT[k] in 'LR' else [rng[0][0], 1 - rng[0][1]] ))
        for q in range(8):
            if q in fac: continue
            g2 = 0
            for c, p in enumerate((px, py)):
                lo_ = rng[c][0] - (float(x0[2 * q + c]) + RC); hi_ = rng[c][1] - (float(x0[2 * q + c]) - RC)
                gap = max(0.0, lo_, -hi_); g2 += gap * gap
            worst_far = min(worst_far, g2 - float(Lq) ** 2)
    print('cube %.3f: witness in-square margin %.4f, others-far margin (gap^2 - L^2) %.4f' % (RC, worst_in, worst_far))
    np.savez(sys.argv[1] + '.nfpoly.npz', lin=lin, H=Hs, T=T, X=X, c0=float(c0))
    if len(sys.argv) > 2:
        boxes(sys.argv[2], x0, float(c0), lin, Hs, K0, Rem4, Elist)


def poly_flat(p):
    """float view of a polynomial: list of (|coef|, index tuple)."""
    return [(abs(float(v)), kk) for kk, v in p.items()]


def flat_absbound(fl, m):
    s = 0.0
    for c, kk in fl:
        t = c
        for i in kk: t *= m[i]
        s += t
    return s


def cd_min(lin, Mq, lo, hi, sweeps=400):
    d = np.clip(np.zeros(len(lin)), lo, hi); Hd = Mq @ d
    for _ in range(sweeps):
        mx = 0.0
        for i in range(len(lin)):
            gi = lin[i] + Hd[i]; ni = min(max(d[i] - gi / Mq[i, i], lo[i]), hi[i]); dl = ni - d[i]
            if dl != 0: Hd += Mq[:, i] * dl; d[i] = ni; mx = max(mx, abs(dl))
        if mx < 1e-17: break
    g = lin + Mq @ d
    corr = sum(min(g[i] * (lo[i] - d[i]), g[i] * (hi[i] - d[i])) for i in range(len(lin)))
    return lin @ d + 0.5 * d @ Mq @ d + corr


def couple(fl, m, dstar):
    """bound |sum c d^alpha| <= sum_i P_i d_i^2 for a degree-4 (or lower) polynomial over |d_i| <= m_i:
    per term, the two factors with the largest |d*_i| / m_i are bounded by m (they sit near the box
    boundary anyway), the other two by (d_i^2 + d_j^2) / 2; lower-degree terms are bounded by m entirely
    (returned as a constant)."""
    P = np.zeros(len(m)); const = 0.0
    for c, kk in fl:
        if len(kk) < 4:
            t = c
            for i in kk: t *= m[i]
            const += t; continue
        if RULE == 'dstar': r = sorted(kk, key=lambda i: -abs(dstar[i]) / max(m[i], 1e-300))
        elif RULE == 'bigm': r = sorted(kk, key=lambda i: -m[i])
        elif RULE == 'fixed': r = list(kk)[::-1]
        else: r = sorted(kk, key=lambda i: m[i])
        a, b, i, j = r[0], r[1], r[2], r[3]
        if MXMODE == 'box': w = c * max(m) ** 2 * 0.5
        elif MXMODE == 'global': w = c * MXG ** 2 * 0.5
        else: w = c * m[a] * m[b] * 0.5
        P[i] += w; P[j] += w
    return P, const


def boxes(fn, x0, c0, lin, H, K0, Rem4, Elist):
    x0f = np.array([float(v) for v in x0])
    rows = [l.split() for l in open(fn)]
    comb = {}
    for (w, R) in Rem4:
        for kk, v in R.items(): comb[kk] = comb.get(kk, 0) + w * v
    REMc = poly_flat({k: v for k, v in comb.items() if v != 0})
    EF = []
    for (w, E) in Elist:
        for c, kk in poly_flat(E): EF.append((float(w) * c, kk))
    print('combined Rem4 sum|coef| %.3e (separate %.3e); E weighted sum|coef| %.3e' % (
        sum(c for c, _ in REMc), sum(float(w) * c for (w, R) in Rem4 for c, _ in poly_flat(R)), sum(c for c, _ in EF)))
    ALL = REMc + EF
    AH = np.abs(H)
    eps = 0.02; ok = 0; stats = []
    for r in rows:
        v = [float(t) for t in r[4:]]
        lo = np.array(v[:16]) - x0f; hi = np.array(v[16:32]) - x0f
        m = np.maximum(np.abs(lo), np.abs(hi))
        rH2 = m @ AH @ m
        umax = math.sqrt(rH2 / (1 - eps)); kap = K0 * umax / (3 * (1 - eps))
        Mq = (1 - kap) * H
        d0, q0 = cd_min2(lin, Mq, lo, hi)
        best = None
        for it in range(3):
            P, const = couple(ALL, m, d0)
            M2 = Mq - 2 * np.diag(P)
            lm = np.linalg.eigvalsh(M2)[0]; sh = max(0.0, -lm + 1e-12)
            d1, q = cd_min2(lin, M2 + sh * np.eye(16), lo, hi)
            q -= 0.5 * sh * (m @ m)
            tot = c0 + q - const
            if best is None or tot > best[0]: best = (tot, q, const, kap, m.max(), P.max(), sh, 2 * P.max() / ((1 - kap) * 0.05))
            d0 = d1
        stats.append(best)
        if best[0] > 0: ok += 1
    stats.sort()
    print('boxes %d  pass %d (kappa < 1: %d)' % (len(rows), ok, sum(1 for s in stats if s[3] < 1)))
    for s in stats[:4]: print('  tot %.3e  q %.3e  const %.3e  kappa %.3f  sup %.4f  Pmax %.3g  shift %.3g  2Pmax/((1-k)0.05) %.3f' % s)
    print('  max 2Pmax/((1-kappa) 0.05) = %.3f, max kappa %.3f' % (max(s[7] for s in stats), max(s[3] for s in stats)))


def cd_min2(lin, Mq, lo, hi, sweeps=400):
    d = np.clip(np.zeros(len(lin)), lo, hi); Hd = Mq @ d
    for _ in range(sweeps):
        mx = 0.0
        for i in range(len(lin)):
            gi = lin[i] + Hd[i]; ni = min(max(d[i] - gi / Mq[i, i], lo[i]), hi[i]); dl = ni - d[i]
            if dl != 0: Hd += Mq[:, i] * dl; d[i] = ni; mx = max(mx, abs(dl))
        if mx < 1e-17: break
    g = lin + Mq @ d
    corr = sum(min(g[i] * (lo[i] - d[i]), g[i] * (hi[i] - d[i])) for i in range(len(lin)))
    return d, lin @ d + 0.5 * d @ Mq @ d + corr


main()
