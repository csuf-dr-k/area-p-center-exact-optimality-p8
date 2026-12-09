"""Discovery tool (NOT part of any proof; untrusted float numerics): size of the region around
the Melissen-Schuur configuration on which the fixed-multiplier Lagrangian
phi = sum_k mu_k g_k (KKT mu) certifies covrad > R_MS by a third-order Taylor argument:

  phi(x0+d) >= R^2 + 1/2 |d|_H^2 - (K_H/6) |d|_H^3,   K_H = sup |D^3 phi[u,u,u]| / |u|_H^3,

so phi > R^2 on { 0 < |d|_H < 3/K_H } (and covrad^2 >= phi where contact vertices are witnesses).

usage: python3 -I -u nearfield8.py [out.json]
"""
import sys, os, json
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf2
LB = nf2.LB
x0 = LB.MS.ravel(); R = LB.R
v0, g0, H0 = nf2.phi_derivs(x0)
ev = np.linalg.eigvalsh(H0)
L = np.linalg.cholesky(H0); LiT = np.linalg.inv(L).T     # u = LiT v has |u|_H = |v|
print('phi(x0)-R^2 = %.2e  |grad| = %.2e  eig(H) in [%.4f, %.4f]' % (v0 - R * R, np.linalg.norm(g0), ev[0], ev[-1]))


def KH(T3, starts=200, rng=np.random.default_rng(1)):
    Tv = np.einsum('ijk,ia,jb,kc->abc', T3, LiT, LiT, LiT)          # tensor in H-orthonormal coordinates
    def f(v):
        n = np.linalg.norm(v); u = v / n
        val = np.einsum('ijk,i,j,k', Tv, u, u, u)
        gu = 3 * np.einsum('ijk,j,k->i', Tv, u, u)
        gv = (gu - (gu @ u) * u) / n
        return -val, -gv
    best = 0.0; arg = None
    for _ in range(starts):
        r = minimize(f, rng.standard_normal(16), jac=True, method='BFGS', options={'maxiter': 500, 'gtol': 1e-10})
        if -r.fun > best:
            best = -r.fun; arg = r.x / np.linalg.norm(r.x)
    return best, arg          # cubic form is odd, so max = max |.|


T0 = nf2.phi_third(x0)
K0, v_arg = KH(T0)
print('K_H(x0) = %.3f -> H-radius 3/K = %.5f  (Euclidean: %.5f .. %.5f)' % (K0, 3 / K0, 3 / K0 / np.sqrt(ev[-1]), 3 / K0 / np.sqrt(ev[0])))
u_arg = LiT @ v_arg
print('  worst direction (Euclidean unit, sup-norm %.3f):' % (np.abs(u_arg / np.linalg.norm(u_arg)).max()), np.round(u_arg / np.linalg.norm(u_arg), 3))
# Frobenius-type crude bound for comparison
print('  crude sum_k mu_k |T_k|_F / lambda_min^1.5 = %.1f' % ((nf2.MU * nf2.TK).sum() / ev[0] ** 1.5))
best = 0
for bits in range(1 << 15):
    s = np.array([1.0] + [1.0 if (bits >> i) & 1 else -1.0 for i in range(15)])
    best = max(best, s @ H0 @ s)
cubeH = np.sqrt(best)
print('max |d|_H over the unit sup-cube = %.4f' % cubeH)
rng = np.random.default_rng(7)
# The sup of K_H over a region and the resulting certified cube are computed in nearfield8b.py
# (probe_data/nearfield_cubes.json).  Here only the value at x0 is reported.
rho = 3 / K0
a_cube = rho / cubeH
# where does phi actually beat R^2 along the worst direction (exact phi, not the Taylor bound)?
for sgn in (1, -1):
    ts = np.linspace(0, 0.2, 2001); last = None
    for t in ts[1:]:
        if nf2.phi_derivs(x0 + sgn * t * u_arg / np.linalg.norm(u_arg))[0] <= R * R:
            last = t; break
    print('  exact phi along worst direction (%+d): first t with phi <= R^2: %s' % (sgn, last))
# directional landscape: min over random directions of the first t where exact phi <= R^2
firsts = []
for _ in range(300):
    u = rng.standard_normal(16); u /= np.linalg.norm(u)
    for t in np.linspace(0.0005, 0.08, 160):
        if nf2.phi_derivs(x0 + t * u)[0] <= R * R:
            firsts.append(t); break
    else:
        firsts.append(np.inf)
firsts = np.array(firsts)
print('exact phi along 300 random directions: phi > R^2 up to Euclidean t=%.4f (min), median %.4f, %d dirs never fail by 0.08'
      % (firsts.min(), np.median(firsts[np.isfinite(firsts)]) if np.isfinite(firsts).any() else np.inf, (~np.isfinite(firsts)).sum()))
out = {'K_H_x0': K0, 'rho_H_at_x0_only': rho, 'cubeH': cubeH, 'a_cube_if_K_const': a_cube, 'eig_min': ev[0], 'eig_max': ev[-1],
       'TK_frob': nf2.TK.tolist(), 'phi_fail_min_t': float(firsts.min())}
if __name__ == '__main__' and len(sys.argv) > 1:
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
print(out)
