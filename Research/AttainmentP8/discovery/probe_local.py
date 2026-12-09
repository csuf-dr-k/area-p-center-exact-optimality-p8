"""Discovery tool (NOT part of any proof): 16-D first/second-order structure of the
Melissen-Schuur 8-covering, using the 14 contact vertex functions g_k(F) (squared distance
from the moving contact vertex to its active centers).  Locally covrad(F)^2 = max_k g_k(F).

usage: python3 -I probe_local.py <path to optimum_hp.json>
"""
import json, sys
import numpy as np
import mpmath as mp
from scipy.optimize import minimize

mp.mp.dps = 50
opt = json.load(open(sys.argv[1]))
a, b, c, d, R = (mp.mpf(opt[k]) for k in 'abcdR')
half = mp.mpf(1) / 2
MS = [(a, b), (1 - a, b), (a, 1 - b), (1 - a, 1 - b), (c, half), (1 - c, half), (half, d), (half, 1 - d)]
X0 = [v for p in MS for v in p]


def edge_vertex(P, Qp, side):
    """point on a side of Q equidistant from P and Qp; side in 'L','R','B','T'"""
    (px, py), (qx, qy) = P, Qp
    if side in 'LR':
        x = 0 if side == 'L' else 1
        t = ((qx - x) ** 2 + qy ** 2 - (px - x) ** 2 - py ** 2) / (2 * (qy - py))
        return (x, t)
    y = 0 if side == 'B' else 1
    t = ((qy - y) ** 2 + qx ** 2 - (py - y) ** 2 - px ** 2) / (2 * (qx - px))
    return (t, y)


def circum(P, Qp, S):
    (ax, ay), (bx, by), (cx, cy) = P, Qp, S
    m11, m12, m21, m22 = 2 * (bx - ax), 2 * (by - ay), 2 * (cx - ax), 2 * (cy - ay)
    r1, r2 = bx * bx + by * by - ax * ax - ay * ay, cx * cx + cy * cy - ax * ax - ay * ay
    det = m11 * m22 - m12 * m21
    return ((r1 * m22 - r2 * m12) / det, (m11 * r2 - m21 * r1) / det)


def sq(u, v):
    return (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2


CONTACTS = [  # (vertex function, owner)
    (lambda F: (0, 0), 0), (lambda F: (1, 0), 1), (lambda F: (0, 1), 2), (lambda F: (1, 1), 3),
    (lambda F: edge_vertex(F[0], F[4], 'L'), 0), (lambda F: edge_vertex(F[1], F[5], 'R'), 1),
    (lambda F: edge_vertex(F[2], F[4], 'L'), 2), (lambda F: edge_vertex(F[3], F[5], 'R'), 3),
    (lambda F: edge_vertex(F[0], F[6], 'B'), 0), (lambda F: edge_vertex(F[1], F[6], 'B'), 1),
    (lambda F: edge_vertex(F[2], F[7], 'T'), 2), (lambda F: edge_vertex(F[3], F[7], 'T'), 3),
    (lambda F: circum(F[4], F[6], F[7]), 4), (lambda F: circum(F[5], F[6], F[7]), 5),
]


def gvec(x):
    F = [(x[2 * i], x[2 * i + 1]) for i in range(8)]
    return [sq(v(F), F[o]) for v, o in CONTACTS]


def jac(x, h=mp.mpf(10) ** -20):
    g0 = gvec(x)
    J = mp.matrix(14, 16)
    for j in range(16):
        xp = list(x); xm = list(x)
        xp[j] += h; xm[j] -= h
        gp, gm = gvec(xp), gvec(xm)
        for k in range(14):
            J[k, j] = (gp[k] - gm[k]) / (2 * h)
    return g0, J


def hess_k(x, k, h=mp.mpf(10) ** -12):
    H = mp.matrix(16, 16)
    f = lambda y: gvec(y)[k]
    f0 = f(x)
    for i in range(16):
        for j in range(i, 16):
            def at(si, sj):
                y = list(x); y[i] += si * h; y[j] += sj * h
                return f(y)
            v = (at(1, 1) - at(1, -1) - at(-1, 1) + at(-1, -1)) / (4 * h * h)
            H[i, j] = H[j, i] = v
    return H


g0, J = jac(X0)
print('g - R^2 (should be ~0):', max(abs(gk - R ** 2) for gk in g0))
Jn = np.array(J.tolist(), dtype=float)
# KKT: J^T mu = 0, sum mu = 1
A = np.vstack([Jn.T, np.ones((1, 14))])
rhs = np.zeros(17); rhs[-1] = 1
mu, res, rk, sv = np.linalg.lstsq(A, rhs, rcond=None)
print('rank(J) =', np.linalg.matrix_rank(Jn, 1e-10), ' KKT residual', np.linalg.norm(A @ mu - rhs))
print('mu =', np.round(mu, 6))
nsJT = np.linalg.svd(Jn.T)[1]
print('singular values of J:', np.round(nsJT, 8))
# high precision mu (solve with mpmath least squares on the 17x14 system)
Am = mp.matrix(17, 14)
for i in range(16):
    for k in range(14):
        Am[i, k] = J[k, i]
for k in range(14):
    Am[16, k] = 1
bm = mp.matrix(17, 1); bm[16] = 1
mum = mp.lu_solve(Am.T * Am, Am.T * bm)
print('hp KKT residual', mp.nstr(mp.norm(Am * mum - bm), 5))
# Hessian of the Lagrangian
H = mp.matrix(16, 16)
for k in range(14):
    H += mum[k] * hess_k(X0, k)
Hn = np.array(H.tolist(), dtype=float)
ev = np.linalg.eigvalsh(Hn)
print('eigenvalues of Lagrangian Hessian (full 16-D):', np.round(ev, 5))
# critical cone = null(J)
U, S, Vt = np.linalg.svd(Jn)
r = int((S > 1e-10).sum())
Z = Vt[r:].T
print('critical cone dimension:', Z.shape[1])
red = Z.T @ Hn @ Z
print('reduced Hessian eigenvalues:', np.round(np.linalg.eigvalsh(red), 6))
# linear growth rate on the orthogonal complement: min over unit delta perp C of max_k J_k.delta
W = Vt[:r].T
best = 1e9
rng = np.random.default_rng(0)
for _ in range(20000):
    z = rng.standard_normal(r); z /= np.linalg.norm(z)
    best = min(best, (Jn @ (W @ z)).max())
print('sampled min over unit delta in C-perp of max_k grad g_k . delta:', best)
json.dump({'mu': [float(m) for m in mum], 'H': Hn.tolist(), 'J': Jn.tolist(), 'conedim': int(Z.shape[1]),
           'red_eig': np.linalg.eigvalsh(red).tolist(), 'full_eig': ev.tolist()},
          open('probe_local.json', 'w'))

# ---- excess at the robust box boundary (double precision, local vertex model) ----
x0 = np.array([float(v) for v in X0]); R2 = float(R) ** 2


def gnum(x):
    return np.array([float(v) for v in gvec([mp.mpf(t) for t in x])])


def g_fast(x):
    F = x.reshape(8, 2)
    def ev(P, Qp, side):
        (px, py), (qx, qy) = P, Qp
        if side in 'LR':
            xx = 0.0 if side == 'L' else 1.0
            t = ((qx - xx) ** 2 + qy ** 2 - (px - xx) ** 2 - py ** 2) / (2 * (qy - py)); return (xx, t)
        yy = 0.0 if side == 'B' else 1.0
        t = ((qy - yy) ** 2 + qx ** 2 - (py - yy) ** 2 - px ** 2) / (2 * (qx - px)); return (t, yy)
    def cc(P, Qp, S):
        (ax, ay), (bx, by), (cx, cy) = P, Qp, S
        m11, m12, m21, m22 = 2 * (bx - ax), 2 * (by - ay), 2 * (cx - ax), 2 * (cy - ay)
        r1, r2 = bx * bx + by * by - ax * ax - ay * ay, cx * cx + cy * cy - ax * ax - ay * ay
        det = m11 * m22 - m12 * m21
        return ((r1 * m22 - r2 * m12) / det, (m11 * r2 - m21 * r1) / det)
    V = [(0, 0), (1, 0), (0, 1), (1, 1), ev(F[0], F[4], 'L'), ev(F[1], F[5], 'R'), ev(F[2], F[4], 'L'),
         ev(F[3], F[5], 'R'), ev(F[0], F[6], 'B'), ev(F[1], F[6], 'B'), ev(F[2], F[7], 'T'), ev(F[3], F[7], 'T'),
         cc(F[4], F[6], F[7]), cc(F[5], F[6], F[7])]
    own = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5]
    return np.array([(V[k][0] - F[own[k]][0]) ** 2 + (V[k][1] - F[own[k]][1]) ** 2 for k in range(14)])


def min_excess_on_face(h, j, s):
    # minimize t s.t. g_k(x0+delta) <= t, delta_j = s*h, |delta_i| <= h
    def obj(z): return z[-1]
    cons = [{'type': 'ineq', 'fun': (lambda z: z[-1] - g_fast(x0 + z[:16]))},
            {'type': 'eq', 'fun': (lambda z: z[j] - s * h)}]
    bnds = [(-h, h)] * 16 + [(None, None)]
    best = None
    for trial in range(4):
        z0 = np.zeros(17); z0[j] = s * h
        if trial:
            z0[:16] += np.random.default_rng(trial).uniform(-h, h, 16) * 0.5; z0[j] = s * h
        z0[-1] = g_fast(x0 + z0[:16]).max()
        r = minimize(obj, z0, constraints=cons, bounds=bnds, method='SLSQP',
                     options={'ftol': 1e-16, 'maxiter': 500})
        if r.success and (best is None or r.fun < best):
            best = r.fun
    return best


for h in [0.0025, 0.005, 0.01]:
    vals = []
    for j in range(16):
        for s in (1, -1):
            v = min_excess_on_face(h, j, s)
            vals.append((np.sqrt(v) - float(R)) if v is not None else np.nan)
    vals = np.array(vals)
    print('h=%.4f  min covrad excess on box faces: %.3e  (median %.3e)' % (h, np.nanmin(vals), np.nanmedian(vals)))
