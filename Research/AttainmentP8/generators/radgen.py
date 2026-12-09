"""Near-field certificate generator for P8Rad.lean (untrusted; every Lean check is mirrored here in exact
rational arithmetic, and the Lean kernel re-checks everything).

Builds the data of the structure `P8Rad.NF` (reference point, ten polynomial witnesses, KKT weights,
aggregated forms, PSD / spectral certificates) and per-box data `(lo, hi, kap, ds, Pv)` for `NF.radOK`,
and emits Lean source.

usage (from generators/):
  python3 -I radgen.py CONSTS out_prefix [boxes.txt [nboxes]]
    CONSTS     discovery/probe_data/loc8_consts_lean.txt (x0 = MS optimum, KKT multipliers)
    boxes.txt  lines "lo_0..lo_15 hi_0..hi_15" in ABSOLUTE MS-frame coordinates (exact decimal or float)
  writes out_prefix.pkl (certificate) and out_prefix.data.lean (Lean data + decide theorems)
"""
import sys, os, math, pickle
from fractions import Fraction as Fr
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'discovery'))
import nfgen as G   # witness Taylor series, LDL helper, constants loader

N = 16
LN, LD = 260300107, 1000000000
RHO = Fr(201, 10000)
SX0, SW, SMU, SX = 40, 44, 24, 20
LAMH = Fr(1, 40)          # target Hq >= LAMH I (min eig of Hq ~ 0.0261)
LAMX = Fr(49, 50)         # target X^T Hq X >= LAMX I


def dy(x, bits, mode='near'):
    s = Fr(x) * (1 << bits)
    n = round(s) if mode == 'near' else (math.floor(s) if mode == 'down' else math.ceil(s))
    return Fr(n, 1 << bits)


# ---------------------------------------------------------------- Lean-mirroring definitions
def lidx(s, c): return 2 * s + c
def idx(m, c): return 2 * m + c


class WP:
    def __init__(self, a, B, Q, T):
        self.a = a; self.B = B; self.Q = Q; self.T = T     # T[a]: list of (b, e, t) (grouped by first index)

    def scat(self, a, b, e):
        return sum((t for (y, z, t) in self.T[a] if y == b and z == e), Fr(0))


class Con:
    def __init__(self, fs, nd, W):
        self.fs = fs; self.nd = nd; self.W = W
        self.g = [2 * fs[a // 2] + a % 2 for a in range(6)]
        self.inv = [None] * N
        for a in range(6): self.inv[self.g[a]] = a
        assert len(set(self.g)) == 6


def uv(c, a): return Fr(1) if a == c else Fr(0)
def beta(w, c, a): return w.B[a] - uv(c, a)
def P0(w, x): return (w.a - x) ** 2
def P1(w, x, c, a): return 2 * (w.a - x) * beta(w, c, a)
def P2(w, x, c, a, b): return beta(w, c, a) * beta(w, c, b) + 2 * (w.a - x) * w.Q[a][b]
def P3(w, x, c, a, b, e): return 2 * beta(w, c, a) * w.Q[b][e] + 2 * (w.a - x) * w.scat(a, b, e)


def CD0(K, x0): return sum(P0(K.W[c], x0[idx(K.fs[0], c)]) for c in range(2))
def CD1(K, x0, a): return sum(P1(K.W[c], x0[idx(K.fs[0], c)], lidx(0, c), a) for c in range(2))
def CD2(K, x0, a, b): return sum(P2(K.W[c], x0[idx(K.fs[0], c)], lidx(0, c), a, b) for c in range(2))
def CD3(K, x0, a, b, e): return sum(P3(K.W[c], x0[idx(K.fs[0], c)], lidx(0, c), a, b, e) for c in range(2))


def sym3(T, a, b, e): return (T(a, b, e) + T(a, e, b) + T(b, a, e) + T(b, e, a) + T(e, a, b) + T(e, b, a)) / 6
def sym2(Q, a, b): return (Q(a, b) + Q(b, a)) / 2


def wrad(w, rho):
    return sum(abs(x) for x in w.B) * rho + sum(abs(w.Q[a][b]) for a in range(6) for b in range(6)) * rho ** 2 \
        + sum(abs(t[2]) for a in range(6) for t in w.T[a]) * rho ** 3


def dvec(s, c, a): return uv(lidx(s, c), a) - uv(lidx(0, c), a)
def svec(s, c, a): return uv(lidx(s, c), a) + uv(lidx(0, c), a)
def Ee0(w, xo, xs): return (xs - xo) * (2 * w.a - (xo + xs))
def Ee1(w, xo, xs, s, c, a): return (xs - xo) * (2 * w.B[a] - svec(s, c, a)) + (2 * w.a - (xo + xs)) * dvec(s, c, a)
def Ee2(w, xo, xs, s, c, a, b): return 2 * (xs - xo) * w.Q[a][b] + dvec(s, c, a) * (2 * w.B[b] - svec(s, c, b))
def Ee3(w, xo, xs, s, c, a, b, e): return 2 * (xs - xo) * w.scat(a, b, e) + 2 * (dvec(s, c, a) * w.Q[b][e])


def resb(e0, e1, e2, e3, rho):
    t1 = sum(abs(e1[a]) for a in range(6))
    t2 = sum(abs(sym2(lambda x, y: e2[x][y], a, b)) for a in range(6) for b in range(6))
    t3 = sum(abs(sym3(lambda x, y, z: e3[x][y][z], a, b, e)) for a in range(6) for b in range(6) for e in range(6))
    return abs(e0) + t1 * rho + t2 * rho ** 2 + t3 * rho ** 3


def eres(K, x0, s, rho):
    """both components combined (the per-component parts cancel only in the sum)"""
    xo = [x0[idx(K.fs[0], c)] for c in range(2)]; xs = [x0[idx(K.fs[s], c)] for c in range(2)]
    W = K.W
    e0 = sum(Ee0(W[c], xo[c], xs[c]) for c in range(2))
    e1 = [sum(Ee1(W[c], xo[c], xs[c], s, c, a) for c in range(2)) for a in range(6)]
    e2 = [[sum(Ee2(W[c], xo[c], xs[c], s, c, a, b) for c in range(2)) for b in range(6)] for a in range(6)]
    e3 = [[[sum(Ee3(W[c], xo[c], xs[c], s, c, a, b, e) for c in range(2)) for e in range(6)] for b in range(6)] for a in range(6)]
    return resb(e0, e1, e2, e3, rho)


def ind(K, s): return Fr(1) if (1 <= s < K.nd) else Fr(0)


def wl(T, m, a): return sum((abs(t) * (m[y] * m[z]) for (y, z, t) in T[a]), Fr(0))


def absv(K, c, a): return abs(beta(K.W[c], lidx(0, c), a)) + sum(ind(K, s) * abs(dvec(s, c, a)) for s in range(3))
def sabs(K, c): return sum(absv(K, c, a) for a in range(6))
def wsum(K, c, mz): return sum(wl(K.W[c].T, mz, a) for a in range(6))


def pen(K, mz, a):
    return sum(wsum(K, c, mz) * absv(K, c, a) + sabs(K, c) * wl(K.W[c].T, mz, a) for c in range(2))


def isDef(K, q): return any(s < K.nd and K.fs[s] == q for s in range(3))


def farOK(K, x0, rho, L2, q):
    v = sum(max(Fr(0), abs(K.W[c].a - x0[idx(q, c)]) - (wrad(K.W[c], rho) + rho)) ** 2 for c in range(2))
    return L2 < v, v - L2


def inSq(K, rho):
    return all(0 <= K.W[c].a - wrad(K.W[c], rho) and K.W[c].a + wrad(K.W[c], rho) <= 1 for c in range(2))


# ---------------------------------------------------------------- build
def ldl(A, lam, bits=40, shrink=Fr(1, 10 ** 9)):
    """A - lam I = L D L^T + R (L unit lower dyadic, D >= 0 dyadic); returns (L, D, eps = sum|R|)."""
    n = len(A)
    Af = np.array([[float(A[i][j] - (lam if i == j else 0)) for j in range(n)] for i in range(n)])
    Lf = np.eye(n); Df = np.zeros(n)
    for j in range(n):
        Df[j] = Af[j, j] - sum(Lf[j, k] ** 2 * Df[k] for k in range(j))
        if Df[j] <= 0: return None
        for i in range(j + 1, n):
            Lf[i, j] = (Af[i, j] - sum(Lf[i, k] * Lf[j, k] * Df[k] for k in range(j))) / Df[j]
    L = [[Fr(1) if i == j else (dy(Lf[i, j], bits) if i > j else Fr(0)) for j in range(n)] for i in range(n)]
    D = [max(Fr(0), dy(Df[i] * (1 - float(shrink)), bits, 'down')) for i in range(n)]
    R = [[A[i][j] - (lam if i == j else 0) - sum(L[i][k] * D[k] * L[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    eps = sum(abs(R[i][j]) for i in range(n) for j in range(n))
    return L, D, eps


def build(consts):
    M = G.load(consts)
    x0 = [dy(v, SX0) for v in M['X0']]
    mu = [dy(M['MUS'][4 + k], SMU) for k in range(10)]
    K = []
    for k in range(10):
        f = list(G.CONF[k]); nd = len(f)
        if nd == 2: f.append(min(q for q in range(8) if q not in f))
        g = [2 * f[a // 2] + a % 2 for a in range(6)]
        vx, vy = G.witness_series(k, [x0[i] for i in g])
        Ws = []
        for ts in (vx, vy):
            a = Fr(0); B = [Fr(0)] * 6; Q = [[Fr(0)] * 6 for _ in range(6)]; T = [[] for _ in range(6)]
            for e, v in sorted(ts.c.items()):
                ix = []
                for i, n in enumerate(e): ix += [i] * n
                v = dy(v, SW)
                if v == 0: continue
                if len(ix) == 0: a = v
                elif len(ix) == 1: B[ix[0]] = v
                elif len(ix) == 2:
                    i, j = ix
                    if i == j: Q[i][i] = v
                    else: Q[i][j] = v / 2; Q[j][i] = v / 2
                else: T[ix[0]].append((ix[1], ix[2], v))
            Ws.append(WP(a, B, Q, T))
        K.append(Con(f, nd, Ws))
    L2 = Fr(LN * LN, LD * LD)
    C = dict(x0=x0, mu=mu, K=K, rho=RHO, L2=L2)
    # local degree data
    S3 = []
    for k in range(10):
        D3 = [[[CD3(K[k], x0, a, b, e) for e in range(6)] for b in range(6)] for a in range(6)]
        S3.append([[[sym3(lambda x, y, z: D3[x][y][z], a, b, e) for e in range(6)] for b in range(6)] for a in range(6)])
    C['S3'] = S3
    D1 = [[CD1(K[k], x0, a) for a in range(6)] for k in range(10)]
    D2 = [[[CD2(K[k], x0, a, b) for b in range(6)] for a in range(6)] for k in range(10)]
    C['lin'] = [sum(mu[k] * D1[k][K[k].inv[i]] for k in range(10) if K[k].inv[i] is not None) for i in range(N)]
    C['Hq'] = [[sum(mu[k] * D2[k][K[k].inv[i]][K[k].inv[j]] for k in range(10) if K[k].inv[i] is not None and K[k].inv[j] is not None)
                for j in range(N)] for i in range(N)]
    C['Cs'] = [[[sum(mu[k] * S3[k][K[k].inv[i]][K[k].inv[j]][K[k].inv[l]] for k in range(10)
                     if K[k].inv[i] is not None and K[k].inv[j] is not None and K[k].inv[l] is not None)
                 for l in range(N)] for j in range(N)] for i in range(N)]
    c0exact = sum(mu[k] * CD0(K[k], x0) for k in range(10)) - sum(mu) * L2
    C['c0'] = dy(c0exact, 80, 'down')
    epsE = sum(mu[k] * sum(ind(K[k], s) * eres(K[k], x0, s, RHO) for s in range(3)) for k in range(10))
    C['epsE'] = dy(epsE, 80, 'up')
    # convexity certificate
    Hq = C['Hq']
    r = ldl(Hq, LAMH + Fr(1, 10 ** 4))
    assert r is not None
    C['LH'], C['DH'], epsH = r
    C['lamH'] = LAMH + Fr(1, 10 ** 4); C['epsH'] = dy(epsH, 60, 'up')
    assert C['lamH'] - C['epsH'] >= LAMH
    # spectral certificate
    Hf = np.array([[float(v) for v in row] for row in Hq])
    Xf = np.linalg.inv(np.linalg.cholesky(Hf)).T
    X = [[dy(Xf[i, j], SX) if i <= j else Fr(0) for j in range(N)] for i in range(N)]
    Bm = [[sum(Hq[i][j] * X[j][b] for j in range(N)) for b in range(N)] for i in range(N)]
    XtHX = [[sum(X[i][a] * Bm[i][b] for i in range(N)) for b in range(N)] for a in range(N)]
    r = ldl(XtHX, LAMX + Fr(1, 10 ** 4))
    assert r is not None
    C['LX'], C['DX'], epsX = r
    C['lamX'] = LAMX + Fr(1, 10 ** 4); C['epsX'] = dy(epsX, 60, 'up')
    assert C['lamX'] - C['epsX'] > 0
    C['X'] = X; C['B'] = Bm; C['XtHX'] = XtHX
    Cs = C['Cs']
    A1 = [[[sum(X[i][a] * Cs[i][j][l] for i in range(N)) for l in range(N)] for j in range(N)] for a in range(N)]
    A2 = [[[sum(X[j][b] * A1[a][j][l] for j in range(N)) for l in range(N)] for b in range(N)] for a in range(N)]
    Mh = [[[sum(X[l][c] * A2[a][b][l] for l in range(N)) for c in range(N)] for b in range(N)] for a in range(N)]
    Gm = [[sum(Mh[a][b][c] * Mh[a2][b][c] for b in range(N) for c in range(N)) for a2 in range(N)] for a in range(N)]
    lmax = np.linalg.eigvalsh(np.array([[float(v) for v in row] for row in Gm]))[-1]
    gam = dy(lmax * 1.002, 16, 'up')
    lamG = gam * Fr(1, 1000)
    r = ldl([[(gam if a == b else 0) - Gm[a][b] for b in range(N)] for a in range(N)], lamG)
    assert r is not None
    C['LG'], C['DG'], epsG = r
    C['lamG'] = lamG; C['epsG'] = dy(epsG, 40, 'up')
    assert C['lamG'] - C['epsG'] >= 0, (float(C['lamG']), float(C['epsG']))
    eta = C['lamX'] - C['epsX']
    C['gam'] = gam; C['gamp'] = dy(gam / eta ** 3, 16, 'up')
    C['A1'] = A1; C['A2'] = A2; C['Mh'] = Mh; C['G'] = Gm
    print('c0 %.4e  epsE %.3e  lamH-epsH %.5f  eta %.5f  gam %.3f  gamp %.3f  (K0-equivalent %.3f)' % (
        float(C['c0']), float(C['epsE']), float(C['lamH'] - C['epsH']), float(eta), float(gam), float(C['gamp']),
        6 * math.sqrt(float(gam)) / 2 ** 1.5), flush=True)
    return C


def check_global(C):
    """mirror of NF.ok (all global Lean checks), in exact arithmetic"""
    x0, mu, K, rho, L2 = C['x0'], C['mu'], C['K'], C['rho'], C['L2']
    for k in range(10):
        assert mu[k] >= 0 and inSq(K[k], rho)
        for q in range(8):
            if not isDef(K[k], q):
                ok, mg = farOK(K[k], x0, rho, L2, q)
                assert ok, (k, q, float(mg))
        for i in range(N):
            for a in range(6): assert (K[k].inv[i] == a) == (K[k].g[a] == i)
    for i in range(N):
        for j in range(N): assert C['Hq'][i][j] == C['Hq'][j][i]
    assert C['c0'] <= sum(mu[k] * CD0(K[k], x0) for k in range(10)) - sum(mu) * L2
    for name, M_, lam, Lm, Dm, eps in (('H', C['Hq'], C['lamH'], C['LH'], C['DH'], C['epsH']),
                                        ('X', C['XtHX'], C['lamX'], C['LX'], C['DX'], C['epsX']),
                                        ('G', [[(C['gam'] if a == b else 0) - C['G'][a][b] for b in range(N)] for a in range(N)],
                                         C['lamG'], C['LG'], C['DG'], C['epsG'])):
        R = sum(abs(M_[i][j] - (lam if i == j else 0) - sum(Lm[i][kk] * Dm[kk] * Lm[j][kk] for kk in range(N)))
                for i in range(N) for j in range(N))
        assert all(d >= 0 for d in Dm) and R <= eps, name
    for i in range(N):
        assert C['X'][i][i] != 0
        for j in range(i): assert C['X'][i][j] == 0
    assert 0 <= C['gam'] <= C['gamp'] * (C['lamX'] - C['epsX']) ** 3 and C['gamp'] >= 0
    print('global checks (exact): OK', flush=True)


# ---------------------------------------------------------------- per box
def box_cert(C, lo, hi):
    """lo, hi: exact rationals in d-coordinates.  Returns dict or (None, reason)."""
    rho = C['rho']
    if not all(-rho <= lo[i] <= hi[i] <= rho for i in range(N)): return None, 'outside cube'
    m = [max(abs(lo[i]), abs(hi[i])) for i in range(N)]
    Hq = C['Hq']
    rH2 = sum(abs(Hq[i][j]) * (m[i] * m[j]) for i in range(N) for j in range(N))
    kap = dy(math.sqrt(float(C['gamp'] * rH2)) * (1 + 1e-12) + 1e-300, 32, 'up')
    while C['gamp'] * rH2 > kap ** 2: kap += Fr(1, 1 << 32)
    if kap > 1: return None, 'kappa > 1'
    K = C['K']; mu = C['mu']
    Pexact = [Fr(0)] * N
    for k in range(10):
        mz = [m[K[k].g[a]] for a in range(6)]
        for a in range(6): Pexact[K[k].g[a]] += mu[k] * pen(K[k], mz, a)
    Pv = [dy(p, 40, 'up') for p in Pexact]
    lamb = C['lamH'] - C['epsH']
    if not all(Pv[i] <= (1 - kap) * lamb for i in range(N)): return None, 'P too large'
    M2 = [[(1 - kap) * Hq[i][j] - (Pv[i] if i == j else 0) for j in range(N)] for i in range(N)]
    lin = C['lin']
    Mf = np.array([[float(v) for v in r] for r in M2]); linf = [float(v) for v in lin]
    lof = [float(v) for v in lo]; hif = [float(v) for v in hi]
    d = np.clip(np.zeros(N), lof, hif); Hd = 2 * Mf @ d
    for _ in range(800):
        mx = 0.0
        for i in range(N):
            gi = linf[i] + Hd[i]; ni = min(max(d[i] - gi / (2 * Mf[i, i]), lof[i]), hif[i]); dl = ni - d[i]
            if dl != 0: Hd += 2 * Mf[:, i] * dl; d[i] = ni; mx = max(mx, abs(dl))
        if mx < 1e-19: break
    ds = [min(max(dy(d[i], 48), lo[i]), hi[i]) for i in range(N)]
    Md = [sum(M2[i][j] * ds[j] for j in range(N)) for i in range(N)]
    q = sum(lin[i] * ds[i] for i in range(N)) + sum(M2[i][j] * (ds[i] * ds[j]) for i in range(N) for j in range(N))
    for i in range(N):
        gi = lin[i] + 2 * Md[i]
        q += min(gi * (lo[i] - ds[i]), gi * (hi[i] - ds[i]))
    val = C['c0'] - C['epsE'] + q
    if not val > 0: return None, 'qp %.3e' % float(val)
    return dict(lo=lo, hi=hi, kap=kap, ds=ds, Pv=Pv, val=val), 'ok'


# ---------------------------------------------------------------- Lean emission
def Q(x):
    x = Fr(x)
    if x.denominator == 1: return '(%d : ℚ)' % x.numerator
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator)


def vec(v): return '![' + ', '.join(Q(x) for x in v) + ']'
def mat(M_): return '![' + ',\n    '.join(vec(r) for r in M_) + ']'
def ten(T): return '![' + ',\n  '.join('![' + ', '.join(vec(r) for r in M_) + ']' for M_ in T) + ']'


def wp_lean(w):
    T = '![' + ', '.join('[' + ', '.join('(%d, %d, %s)' % (b, e, Q(t)) for (b, e, t) in w.T[a]) + ']' for a in range(6)) + ']'
    return '{ a := %s, B := %s, Q := %s, T := %s }' % (Q(w.a), vec(w.B), mat(w.Q), T)


def con_lean(K):
    inv = '![' + ', '.join('none' if x is None else 'some %d' % x for x in K.inv) + ']'
    return ('{ fs := ![%d, %d, %d], nd := %d, inv := %s,\n    W := ![%s,\n      %s] }'
            % (K.fs[0], K.fs[1], K.fs[2], K.nd, inv, wp_lean(K.W[0]), wp_lean(K.W[1])))


def emit_data(C, f, pre='nf'):
    w = f.write
    w('/-! ## Near-field certificate data (generated by `generators/radgen.py`) -/\n\n')
    for k in range(10):
        w('def %s_K%d : Con :=\n  %s\n\n' % (pre, k, con_lean(C['K'][k])))
    for name in ('S3',):
        for k in range(10):
            w('def %s_S3_%d : Fin 6 → Fin 6 → Fin 6 → ℚ :=\n  %s\n\n' % (pre, k, ten(C['S3'][k])))
    for name in ('Cs', 'A1', 'A2', 'Mh'):
        w('def %s_%s : Fin 16 → Fin 16 → Fin 16 → ℚ :=\n  %s\n\n' % (pre, name, ten(C[name])))
    for name in ('Hq', 'LH', 'X', 'B', 'XtHX', 'LX', 'G', 'LG'):
        w('def %s_%s : Fin 16 → Fin 16 → ℚ :=\n  %s\n\n' % (pre, name, mat(C[name])))
    for name in ('x0', 'lin', 'DH', 'DX', 'DG'):
        w('def %s_%s : Fin 16 → ℚ := %s\n\n' % (pre, name, vec(C[name])))
    w('def %s_mu : Fin 10 → ℚ := %s\n\n' % (pre, vec(C['mu'])))
    w('def %s : NF where\n' % pre)
    w('  x0 := %s_x0\n  K := ![%s]\n  mu := %s_mu\n' % (pre, ', '.join('%s_K%d' % (pre, k) for k in range(10)), pre))
    w('  rho := %s\n  L2 := %s\n  c0 := %s\n  epsE := %s\n' % (Q(C['rho']), Q(C['L2']), Q(C['c0']), Q(C['epsE'])))
    w('  lin := %s_lin\n  Hq := %s_Hq\n  S3 := ![%s]\n  Cs := %s_Cs\n' % (pre, pre, ', '.join('%s_S3_%d' % (pre, k) for k in range(10)), pre))
    w('  lamH := %s\n  epsH := %s\n  LH := %s_LH\n  DH := %s_DH\n' % (Q(C['lamH']), Q(C['epsH']), pre, pre))
    w('  X := %s_X\n  B := %s_B\n  XtHX := %s_XtHX\n  lamX := %s\n  epsX := %s\n  LX := %s_LX\n  DX := %s_DX\n'
      % (pre, pre, pre, Q(C['lamX']), Q(C['epsX']), pre, pre))
    w('  A1 := %s_A1\n  A2 := %s_A2\n  Mh := %s_Mh\n  G := %s_G\n  gam := %s\n  lamG := %s\n  epsG := %s\n'
      % (pre, pre, pre, pre, Q(C['gam']), Q(C['lamG']), Q(C['epsG'])))
    w('  LG := %s_LG\n  DG := %s_DG\n  gamp := %s\n\n' % (pre, pre, Q(C['gamp'])))
    for chk in ('chkCon', 'chkS3', 'chkLin', 'chkHq', 'chkCs', 'chkC0', 'chkConv', 'chkX', 'chkA1', 'chkA2', 'chkMh', 'chkG'):
        w('set_option maxHeartbeats 0 in\ntheorem %s_%s : %s.%s = true := by decide +kernel\n\n' % (pre, chk, pre, chk))
    w('theorem %s_ok : %s.ok :=\n  ⟨%s⟩\n\n' % (pre, pre, ', '.join('%s_%s' % (pre, c) for c in
        ('chkCon', 'chkS3', 'chkLin', 'chkHq', 'chkCs', 'chkC0', 'chkConv', 'chkX', 'chkA1', 'chkA2', 'chkMh', 'chkG'))))


def emit_box(f, pre, n, b):
    f.write('def %s_b%d_lo : Fin 16 → ℚ := %s\n' % (pre, n, vec(b['lo'])))
    f.write('def %s_b%d_hi : Fin 16 → ℚ := %s\n' % (pre, n, vec(b['hi'])))
    f.write('def %s_b%d_ds : Fin 16 → ℚ := %s\n' % (pre, n, vec(b['ds'])))
    f.write('def %s_b%d_Pv : Fin 16 → ℚ := %s\n' % (pre, n, vec(b['Pv'])))
    f.write('set_option maxHeartbeats 0 in\ntheorem %s_b%d_ok : %s.radOK %s_b%d_lo %s_b%d_hi %s %s_b%d_ds %s_b%d_Pv = true := by\n  decide +kernel\n\n'
            % (pre, n, pre, pre, n, pre, n, Q(b['kap']), pre, n, pre, n))
    f.write('/-- no covering of radius `r ≤ 0.260300107` has its displacement in box %d -/\n' % n)
    f.write('theorem %s_b%d_excl (d : V) (hd : ∀ i, (%s_b%d_lo i : ℝ) ≤ d i ∧ d i ≤ %s_b%d_hi i) (r : ℝ)\n'
            '    (hr : r ^ 2 ≤ ((%s.L2 : ℚ) : ℝ)) (hcov : ∀ x, inUnitSquare x → ∃ m, sqDist x (cfg %s.x0 d m) ≤ r ^ 2) : False :=\n'
            '  radial_excl %s %s_ok _ _ _ _ _ %s_b%d_ok d hd r hr hcov\n\n' % (pre, n, pre, n, pre, n, pre, pre, pre, pre, pre, n))


# ---------------------------------------------------------------- tree-frame boxes (mirror of P8N.msLo / msHi)
SCN = 1 << 30


def load_syms(consts):
    """acceptance images of the discovery constants: (sw, rx, ry, perm, pinv); perm: tree facility -> MS facility"""
    M = G.load(consts); out = []
    for a in range(int(M['NACC'][0])):
        v = M['ACC%d' % a]; s = int(v[32]); perm = [int(x) for x in v[33:41]]
        pinv = [0] * 8
        for k in range(8): pinv[perm[k]] = k
        out.append((bool(s & 1), bool(s & 2), bool(s & 4), perm, pinv))
    return out


def ms_box(B, S, x0):
    """B: tree box (8 rectangles (x0, x1, y0, y1) in units of 2^-30); exact d-box (lo, hi)"""
    sw, rx, ry, perm, pinv = S
    lo = []; hi = []
    for i in range(N):
        m, c = divmod(i, 2); k = pinv[m]; cc = (1 - c) if sw else c
        refl = rx if cc == 0 else ry
        r = B[k]
        tl = Fr(r[0] if cc == 0 else r[2], SCN); th = Fr(r[1] if cc == 0 else r[3], SCN)
        l, h = (1 - th, 1 - tl) if refl else (tl, th)
        lo.append(l - x0[i]); hi.append(h - x0[i])
    return lo, hi


def rad_ok(C, lo, hi, kap, ds, Pv):
    """exact mirror of NF.radOK"""
    rho = C['rho']
    if not all(-rho <= lo[i] <= ds[i] <= hi[i] <= rho for i in range(N)): return False
    if not (0 <= kap <= 1): return False
    m = [max(abs(lo[i]), abs(hi[i])) for i in range(N)]
    Hq = C['Hq']
    if not C['gamp'] * sum(abs(Hq[i][j]) * (m[i] * m[j]) for i in range(N) for j in range(N)) <= kap ** 2: return False
    K = C['K']; mu = C['mu']
    Pexact = [Fr(0)] * N
    for k in range(10):
        mz = [m[K[k].g[a]] for a in range(6)]
        for a in range(6): Pexact[K[k].g[a]] += mu[k] * pen(K[k], mz, a)
    lamb = C['lamH'] - C['epsH']
    if not all(Pexact[i] <= Pv[i] <= (1 - kap) * lamb for i in range(N)): return False
    M2 = [[(1 - kap) * Hq[i][j] - (Pv[i] if i == j else 0) for j in range(N)] for i in range(N)]
    lin = C['lin']
    q = sum(lin[i] * ds[i] for i in range(N)) + sum(M2[i][j] * (ds[i] * ds[j]) for i in range(N) for j in range(N))
    for i in range(N):
        gi = lin[i] + 2 * sum(M2[i][j] * ds[j] for j in range(N))
        q += min(gi * (lo[i] - ds[i]), gi * (hi[i] - ds[i]))
    return 0 < C['c0'] - C['epsE'] + q


def main():
    C = build(sys.argv[1])
    check_global(C)
    out = sys.argv[2]
    boxes = []
    if len(sys.argv) > 3:
        nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
        x0 = C['x0']; fails = {}
        for line in open(sys.argv[3]):
            v = line.split()
            if len(v) >= 36: v = v[4:36]          # loc8r qdump format: acc ci var ismu lo[16] hi[16] nu[14]
            lo = [Fr(t) - x0[i] for i, t in enumerate(v[:16])]; hi = [Fr(t) - x0[i] for i, t in enumerate(v[16:32])]
            b, why = box_cert(C, lo, hi)
            if b is None: fails[why.split()[0]] = fails.get(why.split()[0], 0) + 1; continue
            boxes.append(b)
            if len(boxes) >= nmax: break
        print('boxes certified %d, failures %s, worst value %.3e' % (len(boxes), fails, min(float(b['val']) for b in boxes) if boxes else 0))
    pickle.dump((C, boxes), open(out + '.pkl', 'wb'))
    with open(out + '.data.lean', 'w') as f:
        emit_data(C, f)
        for n, b in enumerate(boxes): emit_box(f, 'nf', n, b)
    print('written', out + '.data.lean', os.path.getsize(out + '.data.lean'), 'bytes')


if __name__ == '__main__':
    main()
