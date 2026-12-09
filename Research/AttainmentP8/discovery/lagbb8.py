"""Float prototype (NOT rigorous; feasibility/cost probe only): branch-and-bound near the
Melissen-Schuur 8-covering with Lagrangian linear-moving-witness box leaves, ported from the
p = 6 prototype (NonAttainmentP6/generators/b5/lagbb2.py).

A box of configurations (16-D) is EXCLUDED if an LP-weighted combination of linearized
contact functions (witness vertices moving linearly with the configuration) exceeds T = R_hi^2
over the whole box; ACCEPTED if it lies inside the robust boxes (sup-norm half-width ha around
MS); otherwise split.

usage: python3 -I lagbb8.py <root half-width h> <accept half-width ha> <maxnodes> [split: wide|sens]
"""
import itertools, sys, time
import numpy as np
from scipy.optimize import linprog

P = 8
a, b, c, d = 0.20860345214703099427, 0.15569439577864531377, 0.17939330303642032659, 0.24678218823076248596
R = 0.260300105886524943670508646551630603775844
MS = np.array([(a, b), (1 - a, b), (a, 1 - b), (1 - a, 1 - b), (c, .5), (1 - c, .5), (.5, d), (.5, 1 - d)])
T = R ** 2
BALL = 0.0
TR = list(itertools.combinations(range(P), 3))
PR = list(itertools.combinations(range(P), 2))
CT = [('c', cc, None) for cc in [(0, 0), (1, 0), (0, 1), (1, 1)]]
CT += [('ey', pq, yb) for pq in PR for yb in (0, 1)] + [('ex', pq, xb) for pq in PR for xb in (0, 1)]
CT += [('t', t, None) for t in TR]


def vert(kind, S, bd, F):
    if kind == 'c':
        return np.array(S, float)
    if kind == 'ey':
        i, j = S; (x1, y1), (x2, y2) = F[i], F[j]; yb = bd
        if abs(x2 - x1) < 1e-12:
            return None
        return np.array([((x2 ** 2 + (yb - y2) ** 2) - (x1 ** 2 + (yb - y1) ** 2)) / (2 * (x2 - x1)), yb])
    if kind == 'ex':
        i, j = S; (x1, y1), (x2, y2) = F[i], F[j]; xb = bd
        if abs(y2 - y1) < 1e-12:
            return None
        return np.array([xb, (((xb - x2) ** 2 + y2 ** 2) - ((xb - x1) ** 2 + y1 ** 2)) / (2 * (y2 - y1))])
    i, j, k = S
    A = np.array([F[j] - F[i], F[k] - F[i]]) * 2
    bb = np.array([F[j] @ F[j] - F[i] @ F[i], F[k] @ F[k] - F[i] @ F[i]])
    if abs(np.linalg.det(A)) < 1e-12:
        return None
    return np.linalg.solve(A, bb)


def leaf_bound(F0, w):
    F = F0.reshape(P, 2)
    rows = []
    for kind, S, bd in CT:
        p = vert(kind, S, bd, F)
        if p is None or p.min() < -1e-9 or p.max() > 1 + 1e-9:
            continue
        dd = np.sqrt(((F - p) ** 2).sum(1)); dmin = dd.min()
        if dmin < 0.235:
            continue
        facs = [m for m in range(P) if dd[m] < dmin + 1e-9] if kind != 'c' else [int(np.argmin(dd))]
        if kind != 'c' and len(facs) != len(S):
            continue
        A = np.zeros((2, 2 * P)); h = 1e-7
        if kind != 'c':
            for q in range(2 * P):
                Fp = F0.copy(); Fp[q] += h; Fm = F0.copy(); Fm[q] -= h
                A[:, q] = (vert(kind, S, bd, Fp.reshape(P, 2)) - vert(kind, S, bd, Fm.reshape(P, 2))) / (2 * h)
        if kind == 'ey':
            A[1, :] = 0
        if kind == 'ex':
            A[0, :] = 0
        ext = np.abs(A) @ w
        if (p - ext).min() < 0 or (p + ext).max() > 1:
            continue
        own = facs[0]

        def lin(m):
            av = p - F[m]; L = A.copy(); L[0, 2 * m] -= 1; L[1, 2 * m + 1] -= 1
            return av @ av, 2 * av @ L

        C0, G0 = lin(own)
        hiq0 = C0 + np.abs(G0) @ w
        Del = 0.0
        for m in range(P):
            if m == own:
                continue
            Cm, Gm = lin(m)
            short = (C0 - Cm) + np.abs(G0 - Gm) @ w
            gap = np.maximum(0, np.abs(p - F[m]) - ext - w[2 * m:2 * m + 2]); far = gap @ gap
            if far >= hiq0:
                continue
            Del = max(Del, short)
        rows.append((C0 - Del, G0))
    if not rows:
        return -1, None
    K = len(rows); scl = max(1e-12, float(w.max()) ** 2)
    Cv = (np.array([r[0] for r in rows]) - T) / scl; G = np.array([r[1] for r in rows])
    cvec = np.r_[-Cv, w / scl]
    Aub = np.r_[np.c_[G.T, -np.eye(2 * P)], np.c_[-G.T, -np.eye(2 * P)]]; bub = np.zeros(4 * P)
    Aeq = np.r_[np.ones(K), np.zeros(2 * P)][None]
    res = linprog(cvec, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[1], bounds=[(0, None)] * (K + 2 * P), method='highs')
    if res.status != 0:
        return -1, None
    mu = res.x[:K]
    Ct = sum(mu[k] * rows[k][0] for k in range(K)); Gt = sum(mu[k] * rows[k][1] for k in range(K))
    return Ct - np.abs(Gt) @ w, (mu, Gt)


def bb(lo, hi, ha, maxnodes, split, center=None):
    cc = MS.ravel() if center is None else center; alo = cc - ha; ahi = cc + ha
    st = {'leaf': 0, 'acc': 0, 'nodes': 0}; stack = [(lo, hi, 0)]; maxd = 0; t0 = time.time()
    lv0 = np.log(hi - lo).sum(); done = 0.0   # fraction of root volume resolved
    while stack:
        lo, hi, dep = stack.pop(); st['nodes'] += 1; maxd = max(maxd, dep)
        if st['nodes'] > maxnodes:
            st['ABORT'] = True; st['open'] = len(stack); break
        frac = np.exp(np.log(hi - lo).sum() - lv0)
        if BALL > 0:
            inacc = (np.maximum((lo - cc) ** 2, (hi - cc) ** 2)).sum() <= BALL ** 2
        else:
            inacc = np.all(lo >= alo) and np.all(hi <= ahi)
        if inacc:
            st['acc'] += 1; done += frac; continue
        F0 = (lo + hi) / 2; w = (hi - lo) / 2
        bnd, info = leaf_bound(F0, w)
        if bnd > T:
            st['leaf'] += 1; done += frac; continue
        cand = [(hi[i] - lo[i], i, v) for i in range(2 * P) for v in (alo[i], ahi[i]) if lo[i] < v < hi[i]]
        if BALL <= 0 and cand and np.all(hi > alo) and np.all(lo < ahi):
            _, q, mid = max(cand)
        else:
            score = w.copy()
            if split == 'sens' and info is not None:
                score = w * (1 + np.abs(info[1]))
            q = int(np.argmax(score)); mid = F0[q]
            if split == 'look':   # one-step lookahead: maximize the worse child's bound
                bestv = -np.inf
                for qq in np.argsort(-w)[:8]:
                    m_ = F0[qq]; h1_ = hi.copy(); h1_[qq] = m_; l2_ = lo.copy(); l2_[qq] = m_
                    v1, _ = leaf_bound((lo + h1_) / 2, (h1_ - lo) / 2)
                    v2, _ = leaf_bound((l2_ + hi) / 2, (hi - l2_) / 2)
                    v = min(v1, v2) + 1e-3 * max(v1, v2)
                    if v > bestv:
                        bestv, q, mid = v, int(qq), m_
        h1 = hi.copy(); h1[q] = mid; l2 = lo.copy(); l2[q] = mid
        stack.append((lo, h1, dep + 1)); stack.append((l2, hi, dep + 1))
        if st['nodes'] % (100 if split == 'look' else 5000) == 0:
            print(st, 'depth', maxd, 'open', len(stack), 'resolved %.3e' % done, 't', round(time.time() - t0)); sys.stdout.flush()
    st['maxd'] = maxd; st['sec'] = round(time.time() - t0, 1); st['resolved'] = done
    return st


if __name__ == '__main__':
    h = float(sys.argv[1]); ha = float(sys.argv[2]); mx = int(sys.argv[3])
    if ha < 0:          # negative accept parameter = Euclidean ball acceptance of radius -ha
        BALL = -ha; ha = 0.0
    split = sys.argv[4] if len(sys.argv) > 4 else 'wide'
    c0 = MS.ravel()
    if len(sys.argv) > 6:   # competitor mode: center from a JSON list of {'val','F'}, no acceptance
        import json
        c0 = np.array(json.load(open(sys.argv[5]))[int(sys.argv[6])]['F']).ravel()
    print('root half-width', h, 'accept half-width', ha, 'split', split)
    print(bb(c0 - h, c0 + h, ha, mx, split, center=c0))
