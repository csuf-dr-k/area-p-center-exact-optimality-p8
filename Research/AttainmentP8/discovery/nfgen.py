"""Near-field (radial leaf) certificate generator for Lean (untrusted; every condition is re-checked here in
exact rational arithmetic and then by the Lean kernel).

Mathematical design (see REPORT section 18):
  d = F - x0 (16 coordinates, MS frame), cube |d_i| <= RHO.
  Contact k (10 moving contacts) has slots (f0, f1, f2) (f2 a dummy facility for edge contacts) and local
  variables z_{2s+c} = d_{2 f_s + c}.  Its witness is a polynomial p_k(z) (two components, degree <= 3):
      p_c(z) = a_c + sum_a B_c[a] z_a + sum_ab Q_c[a][b] z_a z_b + sum_abe T_c[a][b][e] z_a z_b z_e
  (Q symmetric).  Owner facility f0.  With e_c = p_c - F_{f0,c} = alpha_c + lam_c + Q_c + T_c:
      |p - F_f0|^2 >= sum_c [alpha^2 + 2 alpha lam + lam^2 + 2 alpha Q + 2 lam Q + 2 alpha T + 2 lam T].
  Weighted sum over contacts with mu_k >= 0: c0' + lin.d + d^T Hq d + C(d) + sum_k mu_k sum_c 2 lam T.
  Covering at r <= L:  sum_k mu_k |p_k - F_f0|^2 <= (sum mu) L^2 + sum_k mu_k sum_{q non-owner defining} |E_kq|,
      E_kq = |p - F_f0|^2 - |p - F_q|^2 = (residual of degree <= 3, tiny) + 2 sum_c T_c(z) (z_qc - z_oc).
  Cubic: C(d)^2 <= gam' h(d)^3, h = d^T Hq d (spectral certificate with X, X^T Hq X >= (1-eps) I).
  Per box: kappa^2 >= gam' rH2 (rH2 = sum |Hq_ij| m_i m_j), P from the quartic coupling, Hq - lam I >= 0,
  P_i <= (1 - kappa) lam, convex QP lower bound at d* > 0.

usage: python3 -I nfgen.py CONSTS out.pkl [qdump.txt]
"""
import sys, os, math, pickle, itertools
from fractions import Fraction as Fr
import numpy as np

N = 16
CONT = ['L', 'R', 'L', 'R', 'B', 'B', 'T', 'T', 'C', 'C']
CONF = [[0, 4], [1, 5], [2, 4], [3, 5], [0, 6], [1, 6], [2, 7], [3, 7], [4, 6, 7], [5, 6, 7]]
LN, LD = 260300107, 1000000000
RHO = Fr(201, 10000)               # near-field cube half-width 0.0201
SX0, SW, SMU, SX = 40, 48, 32, 24  # dyadic precisions (bits) of x0, witness coefficients, multipliers, X
LAM = Fr(1, 40)                    # Hq - LAM I >= 0  (min eig of Hq ~ 0.0261)
EPS = Fr(1, 50)
PMODE = os.environ.get('NFP', 'pair')


def dy(x, bits, mode='near'):
    """dyadic rounding of a rational/float to 2^-bits."""
    s = Fr(x) * (1 << bits)
    if mode == 'near': n = round(s)
    elif mode == 'down': n = math.floor(s)
    else: n = math.ceil(s)
    return Fr(n, 1 << bits)


def load(fn):
    M = {}; f = open(fn).read().split(); i = 0
    while i < len(f):
        name = f[i]; n = int(f[i + 1]); M[name] = [float(x) for x in f[i + 2:i + 2 + n]]; i += 2 + n
    return M


# ---------------------------------------------------------------- truncated power series (exact)
class TS:
    D = 3

    def __init__(self, nv, c=None): self.nv = nv; self.c = dict(c) if c else {}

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
        z = (0,) * s.nv; a = s.c[z]; hn = (s - a) * (-1 / a)
        r = TS.const(s.nv, 1); pw = TS.const(s.nv, 1)
        for _ in range(TS.D): pw = pw * hn; r = r + pw
        return r * (1 / a)

    def __truediv__(s, o): return s * o.inv()


def witness_series(k, x0loc):
    t = CONT[k]; z = [TS.var(6, i, x0loc[i]) for i in range(6)]
    if t != 'C':
        px, py, qx, qy = z[:4]
        if t in 'LR':
            X = 0 if t == 'L' else 1
            vx = TS.const(6, X); vy = ((qx - X) * (qx - X) + qy * qy - (px - X) * (px - X) - py * py) / (2 * (qy - py))
        else:
            Y = 0 if t == 'B' else 1
            vy = TS.const(6, Y); vx = ((qy - Y) * (qy - Y) + qx * qx - (py - Y) * (py - Y) - px * px) / (2 * (qx - px))
    else:
        px, py, qx, qy, rx, ry = z
        m11 = 2 * (qx - px); m12 = 2 * (qy - py); m21 = 2 * (rx - px); m22 = 2 * (ry - py)
        r1 = qx * qx + qy * qy - px * px - py * py; r2 = rx * rx + ry * ry - px * px - py * py
        det = m11 * m22 - m12 * m21
        vx = (r1 * m22 - r2 * m12) / det; vy = (m11 * r2 - m21 * r1) / det
    return vx, vy


def ts_dense(ts):
    """dense local data (a, B[6], Q[6][6] symmetric, T[6][6][6] at sorted slots), rounded to 2^-SW."""
    a = Fr(0); B = [Fr(0)] * 6; Q = [[Fr(0)] * 6 for _ in range(6)]; T = [[[Fr(0)] * 6 for _ in range(6)] for _ in range(6)]
    for e, v in ts.c.items():
        idx = []
        for i, n in enumerate(e): idx += [i] * n
        v = dy(v, SW)
        if len(idx) == 0: a = v
        elif len(idx) == 1: B[idx[0]] = v
        elif len(idx) == 2:
            i, j = idx
            if i == j: Q[i][i] = v
            else: Q[i][j] = v / 2; Q[j][i] = v / 2
        else:
            i, j, l = idx; T[i][j][l] = v
    return a, B, Q, T


def ev_poly(w, z):
    a, B, Q, T = w
    s = a + sum(B[i] * z[i] for i in range(6))
    s += sum(Q[i][j] * z[i] * z[j] for i in range(6) for j in range(6))
    s += sum(T[i][j][l] * z[i] * z[j] * z[l] for i in range(6) for j in range(6) for l in range(6))
    return s


def ldl_cert(A, n, delta, bits=32):
    """PSD certificate for exact symmetric A: A = L D L^T + R, L unit lower (dyadic), D >= 0, R diagonally
    dominant.  Float LDL^T of A - delta I, rounded."""
    Af = np.array([[float(A[i][j]) for j in range(n)] for i in range(n)]) - float(delta) * np.eye(n)
    Lf = np.eye(n); Df = np.zeros(n)
    for j in range(n):
        Df[j] = Af[j, j] - sum(Lf[j, k] ** 2 * Df[k] for k in range(j))
        if Df[j] <= 0: return None
        for i in range(j + 1, n):
            Lf[i, j] = (Af[i, j] - sum(Lf[i, k] * Lf[j, k] * Df[k] for k in range(j))) / Df[j]
    L = [[Fr(1) if i == j else (dy(Lf[i, j], bits) if i > j else Fr(0)) for j in range(n)] for i in range(n)]
    D = [dy(Df[i], bits, 'down') for i in range(n)]
    R = [[A[i][j] - sum(L[i][k] * D[k] * L[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    ok = all(D[i] >= 0 for i in range(n)) and all(R[i][i] >= sum(abs(R[i][j]) for j in range(n) if j != i) for i in range(n))
    return (L, D, R) if ok else None


class Cert:
    pass


def build(consts):
    M = load(consts)
    C = Cert()
    C.x0 = [dy(v, SX0) for v in M['X0']]
    C.mu = [dy(M['MUS'][4 + k], SMU) for k in range(10)]
    C.fac = []
    for k in range(10):
        f = list(CONF[k])
        if len(f) == 2: f.append(min(q for q in range(8) if q not in f))
        C.fac.append(f)
    C.ndef = [2 if CONT[k] != 'C' else 3 for k in range(10)]
    C.g = [[2 * C.fac[k][a // 2] + a % 2 for a in range(6)] for k in range(10)]
    C.W = []
    for k in range(10):
        vx, vy = witness_series(k, [C.x0[i] for i in C.g[k]])
        C.W.append((ts_dense(vx), ts_dense(vy)))
    L2 = Fr(LN * LN, LD * LD)
    # degree parts of the per-contact lower bound (local)
    C.d0 = []; C.d1 = []; C.d2 = []; C.d3 = []; C.alpha = []; C.beta = []
    for k in range(10):
        o = C.fac[k][0]; al = []; be = []
        for c in range(2):
            a, B, Q, T = C.W[k][c]
            al.append(a - C.x0[2 * o + c]); be.append([B[i] - (1 if i == c else 0) for i in range(6)])
        C.alpha.append(al); C.beta.append(be)
        d0 = sum(al[c] ** 2 for c in range(2))
        d1 = [sum(2 * al[c] * be[c][i] for c in range(2)) for i in range(6)]
        d2 = [[sum(be[c][i] * be[c][j] + 2 * al[c] * C.W[k][c][2][i][j] for c in range(2)) for j in range(6)] for i in range(6)]
        d3 = [[[sum(2 * be[c][i] * C.W[k][c][2][j][l] + 2 * al[c] * C.W[k][c][3][i][j][l] for c in range(2))
                for l in range(6)] for j in range(6)] for i in range(6)]
        C.d0.append(d0); C.d1.append(d1); C.d2.append(d2); C.d3.append(d3)
    C.musum = sum(C.mu)
    C.Tabs = [[[sum(abs(C.W[k][c][3][b][i][j]) for i in range(6) for j in range(6)) for b in range(6)] for c in range(2)] for k in range(10)]
    C.c0 = sum(C.mu[k] * C.d0[k] for k in range(10)) - C.musum * L2
    inv = [{C.g[k][a]: a for a in range(6)} for k in range(10)]
    C.lin = [sum(C.mu[k] * C.d1[k][inv[k][i]] for k in range(10) if i in inv[k]) for i in range(N)]
    C.Hq = [[sum(C.mu[k] * C.d2[k][inv[k][i]][inv[k][j]] for k in range(10) if i in inv[k] and j in inv[k]) for j in range(N)] for i in range(N)]
    Craw = [[[sum(C.mu[k] * C.d3[k][inv[k][i]][inv[k][j]][inv[k][l]] for k in range(10) if i in inv[k] and j in inv[k] and l in inv[k])
              for l in range(N)] for j in range(N)] for i in range(N)]
    C.Craw = Craw
    # symmetrized cubic coefficients (same cubic form; tight unfolding bound)
    C.Ct = [[[(Craw[i][j][l] + Craw[i][l][j] + Craw[j][i][l] + Craw[j][l][i] + Craw[l][i][j] + Craw[l][j][i]) / 6
              for l in range(N)] for j in range(N)] for i in range(N)]
    # E residual (degree <= 3) bound over the cube, per (k, non-owner defining slot)
    C.epsE = Fr(0)
    for k in range(10):
        o = C.fac[k][0]
        for s in range(1, C.ndef[k]):
            q = C.fac[k][s]
            parts = E_parts(C, k, s)
            C.epsE += C.mu[k] * sum(abs(v) * RHO ** len(key) for key, v in parts.items() if len(key) <= 3)
    # in-square and others-far over the cube
    C.margin_in = None; C.margin_far = None
    for k in range(10):
        rng = []
        for c in range(2):
            a, B, Q, T = C.W[k][c]
            rad = sum(abs(B[i]) for i in range(6)) * RHO + sum(abs(Q[i][j]) for i in range(6) for j in range(6)) * RHO ** 2 \
                + sum(abs(T[i][j][l]) for i in range(6) for j in range(6) for l in range(6)) * RHO ** 3
            rng.append((a, rad))
            mi = min(a - rad, 1 - (a + rad))
            C.margin_in = mi if C.margin_in is None else min(C.margin_in, mi)
        for q in range(8):
            if q in C.fac[k][:C.ndef[k]]: continue
            g2 = Fr(0)
            for c in range(2):
                gap = abs(rng[c][0] - C.x0[2 * q + c]) - rng[c][1] - RHO
                g2 += max(Fr(0), gap) ** 2
            mf = g2 - L2
            C.margin_far = mf if C.margin_far is None else min(C.margin_far, mf)
    return C


def E_parts(C, k, s):
    """polynomial (local monomial tuple -> coefficient) of E = |p - F_o|^2 - |p - F_q|^2
    = sum_c 2 p_c (F_q - F_o)_c + |F_o|^2 - |F_q|^2, q = slot s."""
    o = C.fac[k][0]; q = C.fac[k][s]
    poly = {}

    def add(key, v):
        key = tuple(sorted(key)); poly[key] = poly.get(key, 0) + v
    for c in range(2):
        a, B, Q, T = C.W[k][c]
        dq = 2 * s + c; do = c                   # local indices of F_q,c and F_o,c
        d0 = C.x0[2 * q + c] - C.x0[2 * o + c]
        pt = [((), a)] + [((i,), B[i]) for i in range(6)] + [((i, j), Q[i][j]) for i in range(6) for j in range(6)] \
            + [((i, j, l), T[i][j][l]) for i in range(6) for j in range(6) for l in range(6)]
        for key, v in pt:
            if v == 0: continue
            add(key, 2 * v * d0); add(key + (dq,), 2 * v); add(key + (do,), -2 * v)
        # |F_o|^2 - |F_q|^2 for component c
        add((), C.x0[2 * o + c] ** 2 - C.x0[2 * q + c] ** 2)
        add((do,), 2 * C.x0[2 * o + c]); add((do, do), 1)
        add((dq,), -2 * C.x0[2 * q + c]); add((dq, dq), -1)
    return {k_: v for k_, v in poly.items() if v != 0}


def spectral(C):
    """X (upper triangular, dyadic) with X^T Hq X >= (1-EPS) I, M^ = C o X, G = M M^T, gamma."""
    H = np.array([[float(v) for v in r] for r in C.Hq])
    Lc = np.linalg.cholesky(H); Xf = np.linalg.inv(Lc).T
    X = [[dy(Xf[i, j], SX) if i <= j else Fr(0) for j in range(N)] for i in range(N)]
    XtHX = [[sum(X[i][a] * C.Hq[i][j] * X[j][b] for i in range(N) for j in range(N)) for b in range(N)] for a in range(N)]
    A = [[XtHX[a][b] - ((1 - EPS) if a == b else 0) for b in range(N)] for a in range(N)]
    cX = ldl_cert(A, N, Fr(1, 10 ** 6))
    assert cX is not None, 'X^T Hq X - (1-eps) I not certified'
    Ct = C.Ct
    A1 = [[[sum(X[i][a] * Ct[i][j][l] for i in range(N)) for l in range(N)] for j in range(N)] for a in range(N)]
    A2 = [[[sum(X[j][b] * A1[a][j][l] for j in range(N)) for l in range(N)] for b in range(N)] for a in range(N)]
    Mh = [[[sum(X[l][c] * A2[a][b][l] for l in range(N)) for c in range(N)] for b in range(N)] for a in range(N)]
    G = [[sum(Mh[a][b][c] * Mh[a2][b][c] for b in range(N) for c in range(N)) for a2 in range(N)] for a in range(N)]
    Gf = np.array([[float(v) for v in r] for r in G]); lmax = np.linalg.eigvalsh(Gf)[-1]
    gam = dy(lmax * 1.001 + 1e-9, 20, 'up')
    B = [[(gam if a == b else 0) - G[a][b] for b in range(N)] for a in range(N)]
    cG = ldl_cert(B, N, Fr(1, 10 ** 9) * gam)
    assert cG is not None, 'gamma I - G not certified'
    C.X = X; C.XtHX = XtHX; C.certX = cX; C.A1 = A1; C.A2 = A2; C.Mh = Mh; C.G = G; C.gam = gam; C.certG = cG
    C.gamp = gam / (1 - EPS) ** 3
    cH = ldl_cert([[C.Hq[i][j] - (LAM if i == j else 0) for j in range(N)] for i in range(N)], N, Fr(1, 10 ** 6))
    assert cH is not None, 'Hq - lam I not certified'
    C.certH = cH
    print('spectral: lambda_max(G) %.4f  gamma %s (%.4f)  gamma\' %.4f   equivalent K0 = %.3f' % (
        lmax, gam, float(gam), float(C.gamp), 6 * math.sqrt(float(gam)) / 2 ** 1.5), flush=True)


# ---------------------------------------------------------------- per-box check (mirrors the Lean checker)
def box_P(C, m):
    """quartic coupling: sum_k mu_k [|sum_c 2 lam_c T_c| + sum_q |2 sum_c T_c (z_qc - z_oc)|] <= sum_i P_i d_i^2."""
    P = [Fr(0)] * N
    for k in range(10):
        g = C.g[k]; mz = [m[g[a]] for a in range(6)]
        for c in range(2):
            T = C.W[k][c][3]
            if PMODE == 'pair': w = [sum(abs(T[b][i][j]) * mz[i] * mz[j] for i in range(6) for j in range(6)) for b in range(6)]
            elif PMODE == 'half':
                mk = max(mz); w = [sum(abs(T[b][i][j]) * mz[i] for i in range(6) for j in range(6)) * mk for b in range(6)]
            else:
                mk = max(mz); w = [C.Tabs[k][c][b] * mk * mk for b in range(6)]
            sw = sum(w); be = C.beta[k][c]; sb = sum(abs(x) for x in be)
            for a in range(6):
                # |2 lam T| <= sum_{a,b} |be_a| w_b (z_a^2 + z_b^2)
                P[g[a]] += C.mu[k] * (abs(be[a]) * sw + sb * w[a])
            for s in range(1, C.ndef[k]):
                # |2 T_c (z_qc - z_oc)| <= sum_b w_b (2 z_b^2 + z_qc^2 + z_oc^2)
                for b in range(6): P[g[b]] += C.mu[k] * 2 * w[b]
                P[g[2 * s + c]] += C.mu[k] * sw; P[g[c]] += C.mu[k] * sw
    return P


def check_box(C, lo, hi, want_cert=True):
    """lo, hi: exact rationals (d-coordinates).  Returns (ok, data)."""
    if not all(-RHO <= lo[i] <= hi[i] <= RHO for i in range(N)): return False, 'outside cube'
    m = [max(abs(lo[i]), abs(hi[i])) for i in range(N)]
    rH2 = sum(abs(C.Hq[i][j]) * m[i] * m[j] for i in range(N) for j in range(N))
    kap = dy(math.sqrt(float(C.gamp * rH2)) * (1 + 1e-9) + 1e-30, 40, 'up')
    while kap * kap < C.gamp * rH2: kap += Fr(1, 1 << 40)
    if kap >= 1: return False, 'kappa >= 1'
    P = box_P(C, m)
    if not all(P[i] <= (1 - kap) * LAM for i in range(N)): return False, 'P too large'
    # QP: q(d) = c0 + lin.d + sum M2_ij d_i d_j - epsE, M2 = (1 - kap) Hq - diag(P)  (convex)
    M2 = [[(1 - kap) * C.Hq[i][j] - (P[i] if i == j else 0) for j in range(N)] for i in range(N)]
    lin = [float(v) for v in C.lin]; Mf = np.array([[float(v) for v in r] for r in M2])
    lof = np.array([float(v) for v in lo]); hif = np.array([float(v) for v in hi])
    d = np.clip(np.zeros(N), lof, hif); Hd = 2 * Mf @ d
    for _ in range(600):
        mx = 0.0
        for i in range(N):
            gi = lin[i] + Hd[i]; ni = min(max(d[i] - gi / (2 * Mf[i, i]), lof[i]), hif[i]); dl = ni - d[i]
            if dl != 0: Hd += 2 * Mf[:, i] * dl; d[i] = ni; mx = max(mx, abs(dl))
        if mx < 1e-18: break
    ds = [min(max(dy(d[i], 60), lo[i]), hi[i]) for i in range(N)]
    Md = [sum(M2[i][j] * ds[j] for j in range(N)) for i in range(N)]
    val = C.c0 + sum(C.lin[i] * ds[i] for i in range(N)) + sum(ds[i] * Md[i] for i in range(N)) - C.epsE
    for i in range(N):
        gi = C.lin[i] + 2 * Md[i]
        val += min(gi * (lo[i] - ds[i]), gi * (hi[i] - ds[i]))
    return val > 0, dict(kap=kap, ds=ds, val=val, rH2=rH2, Pmax=max(P))


def main():
    C = build(sys.argv[1])
    print('c0 %.3e  |lin| %.3e  sum mu %s  epsE %.3e  in-square margin %.4f  others-far margin %.4f' % (
        float(C.c0), max(abs(float(v)) for v in C.lin), float(C.musum), float(C.epsE), float(C.margin_in), float(C.margin_far)), flush=True)
    spectral(C)
    pickle.dump(C, open(sys.argv[2], 'wb'))
    if len(sys.argv) > 3:
        x0 = C.x0; ok = 0; n = 0; worst = None; reasons = {}
        for line in open(sys.argv[3]):
            v = line.split()
            lo = [Fr(float(t)) - x0[i] for i, t in enumerate(v[4:20])]; hi = [Fr(float(t)) - x0[i] for i, t in enumerate(v[20:36])]
            good, dat = check_box(C, lo, hi)
            n += 1
            if good:
                ok += 1
                if worst is None or dat['val'] < worst['val']: worst = dat
            else:
                r = dat if isinstance(dat, str) else 'val %.2e' % float(dat['val'])
                reasons[r if isinstance(dat, str) else 'val<=0'] = reasons.get(r if isinstance(dat, str) else 'val<=0', 0) + 1
            if n % 500 == 0: print(' ', n, ok, flush=True)
        print('boxes %d pass %d  fails %s  worst val %.3e (kappa %.3f, Pmax %.3g)' % (n, ok, reasons, float(worst['val']), float(worst['kap']), float(worst['Pmax'])))


if __name__ == '__main__':
    main()
