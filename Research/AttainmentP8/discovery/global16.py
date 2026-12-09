"""Due-diligence multistart search for 8-disk coverings of [0,1]^2 with no symmetry imposed.
Discovery only; a result here proves nothing. Prints the best radii found."""
import sys, numpy as np, multiprocessing as mpr
sys.path.insert(0, sys.argv[1])
from covrad import covering_radius
from scipy.optimize import minimize
RC = 0.26030010588652494367
def run(seed):
    rng = np.random.default_rng(seed)
    x = rng.uniform(0.05, 0.95, 16)
    f = lambda z: covering_radius(np.clip(z, 0, 1).reshape(8, 2))
    best = (f(x), x)
    for it in range(6):
        r = minimize(f, best[1], method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-13, maxiter=20000, adaptive=True))
        if r.fun < best[0] - 1e-15: best = (r.fun, r.x)
        else:
            # random kick
            best = (best[0], best[1]) ; x = best[1] + rng.normal(0, 1e-3, 16)
            r = minimize(f, x, method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-13, maxiter=20000, adaptive=True))
            if r.fun < best[0]: best = (r.fun, r.x)
    return best[0], seed, np.clip(best[1],0,1).tolist()
if __name__ == '__main__':
    N = int(sys.argv[2])
    with mpr.Pool(30) as pool:
        res = sorted(pool.map(run, range(N)))
    print('runs', N, 'R_cand', RC)
    for r in res[:15]:
        print(repr(r[0]), 'seed', r[1], 'diff', r[0]-RC)
    import json; json.dump(res[:50], open('global16_results.json','w'))
