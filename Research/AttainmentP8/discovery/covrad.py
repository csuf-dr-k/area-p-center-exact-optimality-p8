"""Discovery tool (NOT part of any proof): covering radius of p centers on [0,1]^2.

r(F) = max over s in S of min_i |s - F_i|, where S = all pairwise intersections
inside Q of lines from {perpendicular bisectors} U {4 sides of Q} (Melissen-Schuur 1996, Sec. 2).
Vectorized with numpy.
"""
import numpy as np

SIDES = np.array([(1.0, 0.0, 0.0), (1.0, 0.0, 1.0), (0.0, 1.0, 0.0), (0.0, 1.0, 1.0)])
_pair_cache = {}

def _pairs(m):
    if m not in _pair_cache:
        _pair_cache[m] = np.triu_indices(m, 1)
    return _pair_cache[m]

def lines(F):
    F = np.asarray(F, float)
    I, J = _pairs(len(F))
    a = F[J, 0] - F[I, 0]
    b = F[J, 1] - F[I, 1]
    c = (F[J, 0] ** 2 + F[J, 1] ** 2 - F[I, 0] ** 2 - F[I, 1] ** 2) / 2
    return np.vstack([SIDES, np.stack([a, b, c], 1)])

def candidates(F, tol=1e-12):
    L = lines(F)
    I, J = _pairs(len(L))
    a1, b1, c1 = L[I].T
    a2, b2, c2 = L[J].T
    det = a1 * b2 - a2 * b1
    ok = np.abs(det) > 1e-15
    with np.errstate(divide='ignore', invalid='ignore'):
        x = (c1 * b2 - c2 * b1) / det
        y = (a1 * c2 - a2 * c1) / det
    ok &= (x >= -tol) & (x <= 1 + tol) & (y >= -tol) & (y <= 1 + tol)
    return np.clip(np.stack([x[ok], y[ok]], 1), 0, 1)

def covering_radius(F, return_point=False):
    F = np.asarray(F, float)
    S = candidates(F)
    D = np.sqrt(((S[:, None, :] - F[None, :, :]) ** 2).sum(-1)).min(1)
    k = int(np.argmax(D))
    return (D[k], S[k]) if return_point else D[k]

def sym_config(a, b, c, d):
    """4-orbit (a,b) + axis pairs (c,1/2),(1-c,1/2) + (1/2,d),(1/2,1-d)."""
    return np.array([(a, b), (1 - a, b), (a, 1 - b), (1 - a, 1 - b),
                     (c, 0.5), (1 - c, 0.5), (0.5, d), (0.5, 1 - d)])
