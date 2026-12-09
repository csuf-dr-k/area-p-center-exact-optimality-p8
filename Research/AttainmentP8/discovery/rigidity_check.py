"""Discovery check: with the perturbation (a,b,c,d) -> (a-e,b,c+e,d-e) every critical point
becomes strictly covered, and the covering radius of finite grids drops below R."""
import json, mpmath as mp, numpy as np, sys
sys.path.insert(0, sys.argv[1])
from covrad import covering_radius
mp.mp.dps = 60
o = json.load(open('optimum_hp.json')); a,b,c,d,R = (mp.mpf(o[k]) for k in 'abcdR')
half = mp.mpf(1)/2
def cfg(a,b,c,d): return [(a,b),(1-a,b),(a,1-b),(1-a,1-b),(c,half),(1-c,half),(half,d),(half,1-d)]
crit = [(0,0),(0,1),(1,0),(1,1),(0,2*b),(0,1-2*b),(1,2*b),(1,1-2*b),(2*a,0),(1-2*a,0),(2*a,1),(1-2*a,1),(c+R,half),(1-c-R,half)]
for e in [mp.mpf('1e-3'), mp.mpf('1e-6')]:
    F = cfg(a-e,b,c+e,d-e)
    worst = max(min(mp.sqrt((x-p)**2+(y-q)**2) for p,q in F) for x,y in crit)
    print('eps',e,' max over critical points of nearest distance - R =', mp.nstr(worst-R,5))
F0 = np.array([[float(u),float(v)] for u,v in cfg(a,b,c,d)])
for e in [1e-3,1e-4,1e-5]:
    Fe = np.array([[float(u),float(v)] for u,v in cfg(a-e,b,c+e,d-e)])
    for n in [101, 401]:
        g = np.linspace(0,1,n); G = np.array([(x,y) for x in g for y in g])
        def r(F): return np.sqrt(((G[:,None,:]-F[None])**2).sum(-1)).min(1).max()
        print('eps',e,'grid',n,'rho(grid) upper bound with perturbed cfg - R =', r(Fe)-float(R), ' unperturbed:', r(F0)-float(R))
    print('   full-square covering radius of perturbed cfg - R =', covering_radius(Fe)-float(R))
