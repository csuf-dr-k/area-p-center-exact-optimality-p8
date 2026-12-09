import sys, numpy as np
sys.path.insert(0, sys.argv[1])
from covrad import covering_radius, sym_config
from scipy.optimize import minimize
f = lambda x: covering_radius(sym_config(*x))
best=(9,None)
rng=np.random.default_rng(0)
for t in range(12):
    x0 = np.array([0.206,0.152,0.18,0.245]) + (rng.normal(0,0.02,4) if t else 0)
    r = minimize(f, x0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-15, maxiter=3000))
    for _ in range(3):
        r = minimize(f, r.x, method='Nelder-Mead', options=dict(xatol=1e-13, fatol=1e-16, maxiter=3000))
    print(t, repr(r.fun), r.x.tolist(), flush=True)
    if r.fun<best[0]: best=(r.fun,r.x)
print('BEST', repr(best[0]), best[1].tolist())
