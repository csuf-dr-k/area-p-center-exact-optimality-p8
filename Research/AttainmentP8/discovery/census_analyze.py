"""Discovery tool (NOT part of any proof): refine Lloyd census fixed points to local minimax
optima of the covering radius (SLSQP on the epigraph over the near-active Voronoi vertex
functions), then cluster modulo the 8 symmetries of the square and relabeling.

usage: python3 -I census_analyze.py <census dir> <max covrad to refine> <out.json>
"""
import glob, json, sys, itertools
import numpy as np
from scipy.optimize import minimize, linear_sum_assignment

RMS = 0.260300105886524943670508646551630603775844
P = 8
PAIRS = list(itertools.combinations(range(P), 2))
TRIPLES = list(itertools.combinations(range(P), 3))


def vertices(F):
    """all candidate Voronoi vertices inside Q with their defining data and nearest distance"""
    out = []
    for c in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        out.append(('c', c, None))
    for i, j in PAIRS:
        for side in 'LRBT':
            v = edge_v(F, i, j, side)
            if v is not None and -1e-12 <= v[0] <= 1 + 1e-12 and -1e-12 <= v[1] <= 1 + 1e-12:
                out.append(('e', (i, j, side), v))
    for i, j, k in TRIPLES:
        v = circ(F, i, j, k)
        if v is not None and 0 <= v[0] <= 1 and 0 <= v[1] <= 1:
            out.append(('t', (i, j, k), v))
    res = []
    for typ, data, v in out:
        pt = np.array(data if typ == 'c' else v, float)
        d2 = ((F - pt) ** 2).sum(1)
        res.append((typ, data, pt, d2.min(), int(d2.argmin())))
    return res


def edge_v(F, i, j, side):
    (px, py), (qx, qy) = F[i], F[j]
    if side in 'LR':
        x = 0.0 if side == 'L' else 1.0
        den = 2 * (qy - py)
        if abs(den) < 1e-14:
            return None
        return (x, ((qx - x) ** 2 + qy ** 2 - (px - x) ** 2 - py ** 2) / den)
    y = 0.0 if side == 'B' else 1.0
    den = 2 * (qx - px)
    if abs(den) < 1e-14:
        return None
    return (((qy - y) ** 2 + qx ** 2 - (py - y) ** 2 - px ** 2) / den, y)


def circ(F, i, j, k):
    (ax, ay), (bx, by), (cx, cy) = F[i], F[j], F[k]
    m11, m12, m21, m22 = 2 * (bx - ax), 2 * (by - ay), 2 * (cx - ax), 2 * (cy - ay)
    det = m11 * m22 - m12 * m21
    if abs(det) < 1e-14:
        return None
    r1, r2 = bx * bx + by * by - ax * ax - ay * ay, cx * cx + cy * cy - ax * ax - ay * ay
    return ((r1 * m22 - r2 * m12) / det, (m11 * r2 - m21 * r1) / det)


def covrad(F):
    return np.sqrt(max(v[3] for v in vertices(F)))


def gfun(spec):
    typ, data, owner = spec
    if typ == 'c':
        c = np.array(data, float)
        return lambda F: ((c - F[owner]) ** 2).sum()
    if typ == 'e':
        i, j, side = data
        def ge(F):
            v = edge_v(F, i, j, side)
            return 10.0 if v is None else ((np.array(v) - F[i]) ** 2).sum()
        return ge
    i, j, k = data

    def gt(F):
        v = circ(F, i, j, k)
        return 10.0 if v is None else ((np.array(v) - F[i]) ** 2).sum()
    return gt


def refine(F, delta=0.004, rounds=6):
    F = F.copy()
    for _ in range(rounds):
        V = vertices(F)
        r2 = max(v[3] for v in V)
        specs = []
        for typ, data, pt, d2, own in V:
            if d2 >= (np.sqrt(r2) - delta) ** 2:
                specs.append((typ, data, own))
        gs = [gfun(s) for s in specs]
        z0 = np.r_[F.ravel(), r2]
        cons = [{'type': 'ineq', 'fun': (lambda z, g=g: z[-1] - g(z[:-1].reshape(P, 2)))} for g in gs]
        r = minimize(lambda z: z[-1], z0, constraints=cons, bounds=[(0, 1)] * (2 * P) + [(0, 1)],
                     method='SLSQP', options={'maxiter': 300, 'ftol': 1e-15})
        Fn = np.clip(r.x[:-1].reshape(P, 2), 0, 1)
        if covrad(Fn) <= covrad(F) + 1e-15:
            moved = np.abs(Fn - F).max()
            F = Fn
            if moved < 1e-12:
                break
        else:
            break
    return F


def images(G):
    out = []
    for s in range(8):
        H = G.copy()
        if s & 1:
            H = H[:, ::-1].copy()
        if s & 2:
            H[:, 0] = 1 - H[:, 0]
        if s & 4:
            H[:, 1] = 1 - H[:, 1]
        out.append(H)
    return out


def symdist(F, G):
    best = 9
    for H in images(G):
        C = np.abs(F[:, None, :] - H[None]).max(2)
        r, c = linear_sum_assignment(C)
        best = min(best, C[r, c].max())
    return best


def canon(F, q=50):
    keys = []
    for H in images(F):
        G = np.round(H * q).astype(int)
        G = G[np.lexsort((G[:, 1], G[:, 0]))]
        keys.append(tuple(G.ravel()))
    return min(keys)


def work(row):
    F0 = row[1:].reshape(P, 2)
    try:
        F = refine(F0)
    except Exception:
        F = F0
    return covrad(F), F


if __name__ == '__main__':
    from multiprocessing import Pool
    rows = []
    for f in glob.glob(sys.argv[1] + '/c_*.txt'):
        for line in open(f):
            rows.append(np.array(line.split(), float))
    rows = np.array(rows)
    rows = rows[np.argsort(rows[:, 0])]
    thr = float(sys.argv[2])
    print('census rows (Lloyd covrad <= 0.2625):', len(rows))
    sel = rows[rows[:, 0] <= thr]
    groups = {}
    for row in sel:
        k = canon(row[1:].reshape(P, 2))
        if k not in groups:
            groups[k] = [row, 0]
        groups[k][1] += 1
    reps_in = [g[0] for g in groups.values()]
    counts = [g[1] for g in groups.values()]
    print('rows <= %.4f: %d; coarse symmetry classes (grid 1/50): %d' % (thr, len(sel), len(reps_in)))
    with Pool(36) as pool:
        out = pool.map(work, reps_in, chunksize=4)
    a, b, c, d = 0.20860345214703099427, 0.15569439577864531377, 0.17939330303642032659, 0.24678218823076248596
    MS = np.array([(a, b), (1 - a, b), (a, 1 - b), (1 - a, 1 - b), (c, .5), (1 - c, .5), (.5, d), (.5, 1 - d)])
    order = np.argsort([v for v, _ in out])
    reps = []
    for idx in order:
        val, F = out[idx]
        hit = None
        for rep in reps:
            if abs(rep['val'] - val) < 2e-4 and symdist(F, rep['F']) < 0.01:
                hit = rep
                break
        if hit is None:
            reps.append({'val': val, 'F': F, 'count': counts[idx], 'dMS': symdist(F, MS)})
        else:
            hit['count'] += counts[idx]
    print('distinct refined local optima (mod symmetry, 0.01 sup-norm clusters):', len(reps))
    for r in reps[:40]:
        print('  covrad %.10f  excess %+.3e  census hits %6d  sup-dist to MS images %.4f' %
              (r['val'], r['val'] - RMS, r['count'], r['dMS']))
    json.dump({'n_rows': int(len(rows)), 'n_sel': int(len(sel)), 'n_classes': len(reps_in),
               'reps': [{'val': r['val'], 'count': r['count'], 'dMS': r['dMS'], 'F': r['F'].tolist()} for r in reps]},
              open(sys.argv[3], 'w'), indent=1)
