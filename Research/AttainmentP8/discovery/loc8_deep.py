"""Discovery tool (NOT part of any proof): characterize deep nodes dumped by loc8x (option dump=D).
For each dumped (contracted) box: covering radius of the box centre minus R_MS, the minimum of the
covering radius over a local search started at the centre and kept inside the box, the nearest census
representative modulo symmetry/relabeling (sup-norm, Hungarian matching), and the box widths.

usage: python3 -I loc8_deep.py probe_data/loc8_dump.txt [max_lines]
"""
import sys, os, json
import numpy as np
from scipy.optimize import linear_sum_assignment, minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from covrad import covering_radius

R = 0.26030010588652497
reps = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'probe_data', 'census_reps.json')))['reps']
MS = np.array([(0.20860345214703099, 0.15569439577864531), (0.79139654785296901, 0.15569439577864531),
               (0.20860345214703099, 0.84430560422135469), (0.79139654785296901, 0.84430560422135469),
               (0.17939330303642033, .5), (0.82060669696357967, .5), (.5, 0.24678218823076249), (.5, 0.75321781176923751)])
allreps = [('MS', R, np.array(MS))] + [('c%d' % i, r['val'], np.array(r['F'])) for i, r in enumerate(reps)]


def syms(F):
    for s in range(8):
        G = F.copy()
        if s & 1: G = G[:, ::-1].copy()
        if s & 2: G[:, 0] = 1 - G[:, 0]
        if s & 4: G[:, 1] = 1 - G[:, 1]
        yield G


def nearest(F):
    best = (9, None, None)
    for name, val, Rf in allreps:
        for G in syms(Rf):
            D = np.abs(F[:, None, :] - G[None]).max(2)
            a, b = linear_sum_assignment(D)
            v = D[a, b].max()
            if v < best[0]:
                best = (v, name, val)
    return best


def boxmin(lo, hi, c):
    """crude local minimum of the covering radius inside the box (Nelder-Mead on a clipped point)"""
    f = lambda x: covering_radius(np.clip(x, lo, hi).reshape(8, 2))
    r = minimize(f, c, method='Nelder-Mead', options={'maxfev': 1500, 'xatol': 1e-7, 'fatol': 1e-9})
    return min(r.fun, f(c))


rows = [l.split() for l in open(sys.argv[1])]
mx = int(sys.argv[2]) if len(sys.argv) > 2 else len(rows)
rng = np.random.default_rng(0)
if len(rows) > mx:
    rows = [rows[i] for i in sorted(rng.choice(len(rows), mx, replace=False))]
out = []
for t in rows:
    sid, d, why, marg = int(t[0]), int(t[1]), t[2], float(t[3])
    v = np.array([float(x) for x in t[4:]]); lo, hi = v[:16], v[16:]
    c = (lo + hi) / 2; F = c.reshape(8, 2)
    ex = covering_radius(F) - R
    bm = boxmin(lo, hi, c) - R
    nd, nm, nv = nearest(F)
    out.append((sid, d, why, ex, bm, nd, nm, nv - R, float((hi - lo).max()), float(np.median(hi - lo))))
out = np.array(out, dtype=object)
ex = np.array([o[3] for o in out], float); bm = np.array([o[4] for o in out], float); nd = np.array([o[5] for o in out], float)
print('deep nodes analysed %d (depth %d..%d)' % (len(out), min(o[1] for o in out), max(o[1] for o in out)))
print('covrad(centre) - R_MS: quantiles 10/50/90%%: %.2e %.2e %.2e' % tuple(np.percentile(ex, [10, 50, 90])))
print('local min of covrad in box - R_MS: quantiles 10/50/90%%: %.2e %.2e %.2e ; fraction < 1e-3: %.2f' % (*np.percentile(bm, [10, 50, 90]), (bm < 1e-3).mean()))
print('box max width quantiles 10/50/90%%: %.3f %.3f %.3f' % tuple(np.percentile([o[8] for o in out], [10, 50, 90])))
from collections import Counter
print('nearest representative (sup-dist < 0.05):', Counter(o[6] for o in out if o[5] < 0.05), ' none within 0.05:', int((nd >= 0.05).sum()))
print('nearest representative overall:', Counter(o[6] for o in out).most_common(6))
print('examples (sid, depth, leaf, excess_centre, excess_boxmin, nearest_dist, rep, rep_val-R):')
for o in out[:12]:
    print('  ', o[0], o[1], o[2], '%.2e %.2e %.3f %s %+.2e' % (o[3], o[4], o[5], o[6], o[7]))
