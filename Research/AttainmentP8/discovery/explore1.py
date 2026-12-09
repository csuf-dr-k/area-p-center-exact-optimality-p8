import sys, numpy as np
sys.path.insert(0, sys.argv[1])
from covrad import covering_radius, sym_config
from scipy.optimize import minimize
rng = np.random.default_rng(1)
best = (9, None)
for trial in range(200):
    x0 = rng.uniform([0.05, 0.05, 0.0, 0.05], [0.45, 0.45, 0.45, 0.45])
    f = lambda x: covering_radius(sym_config(*x))
    r = minimize(f, x0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-14, maxiter=4000))
    r = minimize(f, r.x, method='Nelder-Mead', options=dict(xatol=1e-13, fatol=1e-15, maxiter=4000))
    if r.fun < best[0]:
        best = (r.fun, r.x)
        print(trial, r.fun, r.x, flush=True)
print('BEST', best)
