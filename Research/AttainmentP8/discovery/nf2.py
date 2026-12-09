"""Discovery tool (NOT part of any proof; float prototype): second-order (curvature-aware)
Lagrangian box leaf near the Melissen-Schuur configuration, in the MS frame.

For a box c +- w (16-D): phi_mu(c+d) >= phi(c) + grad.d + 1/2 d^T H d - sum_k mu_k |T_k|_F/6 |w_{S_k}|^3 * SAFE,
minimized over the box (convex QP after a PSD shift).  covrad^2 >= phi_mu when every contact vertex
is a legitimate witness (checked with a crude Lipschitz margin).  Excluded if the bound > T.

usage (shell test): python3 -I nf2.py <outer half-width> <accept half-width> <maxnodes> [lin]
"""
import sys, os, time, json
import numpy as np
import sympy as sp
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lagbb8 as LB

SAFE = 1.25
px, py, qx, qy, rx, ry = sp.symbols('px py qx qy rx ry')


def _mk(vx, vy, V):
    g = (vx - V[0]) ** 2 + (vy - V[1]) ** 2
    n = len(V)
    gr = [sp.diff(g, v) for v in V]
    he = [[sp.diff(gr[i], V[j]) for j in range(n)] for i in range(n)]
    jv = [[sp.diff(vx, v) for v in V], [sp.diff(vy, v) for v in V]]
    f = sp.lambdify([V], [g, gr, he, [vx, vy], jv], cse=True)
    return f


def _edge(side):
    V = [px, py, qx, qy]
    if side in 'LR':
        x = 0 if side == 'L' else 1
        return _mk(sp.Integer(x), ((qx - x) ** 2 + qy ** 2 - (px - x) ** 2 - py ** 2) / (2 * (qy - py)), V)
    y = 0 if side == 'B' else 1
    return _mk(((qy - y) ** 2 + qx ** 2 - (py - y) ** 2 - px ** 2) / (2 * (qx - px)), sp.Integer(y), V)


def _circ():
    V = [px, py, qx, qy, rx, ry]
    m11, m12, m21, m22 = 2 * (qx - px), 2 * (qy - py), 2 * (rx - px), 2 * (ry - py)
    r1, r2 = qx * qx + qy * qy - px * px - py * py, rx * rx + ry * ry - px * px - py * py
    det = m11 * m22 - m12 * m21
    return _mk((r1 * m22 - r2 * m12) / det, (m11 * r2 - m21 * r1) / det, V)


TPL = {s: _edge(s) for s in 'LRBT'}; TPL['C'] = _circ()
_loc = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'probe_data', 'probe_local.json')))
MU = np.array(_loc['mu'][4:])
CON = [('L', (0, 4)), ('R', (1, 5)), ('L', (2, 4)), ('R', (3, 5)), ('B', (0, 6)), ('B', (1, 6)),
       ('T', (2, 7)), ('T', (3, 7)), ('C', (4, 6, 7)), ('C', (5, 6, 7))]
IDX = [[2 * f + e for f in fac for e in (0, 1)] for _, fac in CON]
T = LB.T


def con_eval(k, z, jac=False):
    g, g1, g2, vv, jv = TPL[CON[k][0]](z)
    out = (g, np.array(g1, float), np.array(g2, float), np.array(vv, float))
    return out + (np.array(jv, float),) if jac else out


def con_third(k, z, h=1e-4):
    """third-derivative tensor of contact k at local coords z (central differences of the exact Hessian)"""
    n = len(z); T3 = np.zeros((n, n, n))
    for j in range(n):
        zp = np.array(z, float); zm = zp.copy(); zp[j] += h; zm[j] -= h
        T3[:, :, j] = (con_eval(k, zp)[2] - con_eval(k, zm)[2]) / (2 * h)
    return T3


def phi_derivs(x, mu=None):
    mu = MU if mu is None else mu
    v = 0.0; gr = np.zeros(16); he = np.zeros((16, 16))
    for k, (idx, m) in enumerate(zip(IDX, mu)):
        g, g1, g2, _ = con_eval(k, x[idx]); v += m * g; gr[idx] += m * g1; he[np.ix_(idx, idx)] += m * g2
    return v, gr, he


def phi_third(x, mu=None):
    mu = MU if mu is None else mu
    T3 = np.zeros((16, 16, 16))
    for k, (idx, m) in enumerate(zip(IDX, mu)):
        T3[np.ix_(idx, idx, idx)] += m * con_third(k, x[idx])
    return T3


# sup of |T_k|_F over a sup-ball of radius 0.02 around MS (sampled; float probe constant)
_rng = np.random.default_rng(3); _x0 = LB.MS.ravel()
TK = np.zeros(len(CON))
for _ in range(40):
    _x = _x0 + _rng.uniform(-0.02, 0.02, 16)
    for _k, _idx in enumerate(IDX):
        TK[_k] = max(TK[_k], np.sqrt((con_third(_k, _x[_idx]) ** 2).sum()))


def leaf2(c, w, mu=MU, T=None):
    """lower bound on covrad^2 over the box c +- w (MS frame); returns (bound, info)"""
    T = LB.T if T is None else T
    F = c.reshape(8, 2)
    v = 0.0; gr = np.zeros(16); he = np.zeros((16, 16)); loss = 0.0
    for (tp, fac), idx, m in zip(CON, IDX, mu):
        if m <= 0:
            continue
        z = c[idx]
        k = CON.index((tp, fac))
        g, g1, g2, vv, jv = con_eval(k, z, jac=True)
        # witness legitimacy (interval-style, float): vertex range from its Jacobian (+ 2nd-order pad),
        # g upper bound from gradient/Hessian; every non-defining facility box must be farther.
        wl = w[idx]; wn = np.linalg.norm(wl)
        pad = 25 * wn * wn
        vr = np.abs(jv) @ wl * 1.1 + pad
        if tp != 'C':
            vr[0 if tp in 'LR' else 1] = 0.0          # the edge coordinate is exact
        if (vv - vr).min() < 0 or (vv + vr).max() > 1:
            return -1.0, 'vertex'
        ghi = g + np.abs(g1) @ wl * 1.1 + 0.5 * np.abs(g2).sum() * wn * wn * 1.5
        for q in range(8):
            if q in fac:
                continue
            gapv = np.maximum(0, np.abs(vv - F[q]) - vr - w[2 * q:2 * q + 2])
            if gapv @ gapv <= ghi:
                return -1.0, 'witness'
        v += m * g; gr[idx] += m * g1; he[np.ix_(idx, idx)] += m * g2
        loss += m * SAFE * TK[CON.index((tp, fac))] / 6 * wn ** 3
    lmin = np.linalg.eigvalsh(he)[0]
    s = max(0.0, -lmin + 1e-12)
    Hs = he + s * np.eye(16)
    q = lambda d: gr @ d + 0.5 * d @ Hs @ d
    qg = lambda d: gr + Hs @ d
    r = minimize(q, np.zeros(16), jac=qg, method='L-BFGS-B', bounds=list(zip(-w, w)),
                 options={'maxiter': 200, 'ftol': 1e-15, 'gtol': 1e-14})
    ds = r.x; gs = qg(ds)
    qmin = q(ds) + np.minimum(gs * (-w - ds), gs * (w - ds)).sum()     # convexity: valid lower bound
    bound = v + qmin - 0.5 * s * (w @ w) - loss
    return bound, (v - T, qmin, loss, s)


def bb(lo, hi, ha, maxnodes, uselin=False, center=None):
    cc = LB.MS.ravel() if center is None else center
    alo = cc - ha; ahi = cc + ha
    st = {'nodes': 0, 'acc': 0, 'L2': 0, 'L1': 0}; stack = [(lo, hi)]; lv0 = np.log(hi - lo).sum(); done = 0.0
    t0 = time.time(); why = {}
    while stack:
        lo, hi = stack.pop(); st['nodes'] += 1
        if st['nodes'] > maxnodes:
            st['ABORT'] = 1; st['open'] = len(stack); break
        frac = np.exp(np.log(hi - lo).sum() - lv0)
        if np.all(lo >= alo) and np.all(hi <= ahi):
            st['acc'] += 1; done += frac; continue
        c = (lo + hi) / 2; w = (hi - lo) / 2
        b2, info = leaf2(c, w)
        if b2 > LB.T:
            st['L2'] += 1; done += frac; continue
        if isinstance(info, str):
            why[info] = why.get(info, 0) + 1
        if uselin:
            b1, _ = LB.leaf_bound(c, w)
            if b1 > LB.T:
                st['L1'] += 1; done += frac; continue
        cand = [(hi[i] - lo[i], i, vv) for i in range(16) for vv in (alo[i], ahi[i]) if lo[i] < vv < hi[i]]
        if cand and np.all(hi > alo) and np.all(lo < ahi):
            _, qd, mid = max(cand)
        else:
            qd = int(np.argmax(w)); mid = c[qd]
        h1 = hi.copy(); h1[qd] = mid; l2 = lo.copy(); l2[qd] = mid
        stack.append((l2, hi)); stack.append((lo, h1))
        if st['nodes'] % 20000 == 0:
            print(st, 'resolved %.4f' % done, 'open', len(stack), 't', round(time.time() - t0), why); sys.stdout.flush()
    st['resolved'] = done; st['sec'] = round(time.time() - t0, 1); st['why'] = why
    return st


if __name__ == '__main__':
    h = float(sys.argv[1]); ha = float(sys.argv[2]); mx = int(sys.argv[3]); uselin = len(sys.argv) > 4 and sys.argv[4] == 'lin'
    c0 = LB.MS.ravel()
    b0, inf0 = leaf2(c0, np.zeros(16))
    print('leaf2 at MS with zero width: bound - T = %.3e' % (b0 - LB.T), inf0)
    print('outer', h, 'accept', ha, 'lin' if uselin else '')
    print(bb(c0 - h, c0 + h, ha, mx, uselin))
