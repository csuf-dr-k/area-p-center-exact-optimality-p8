"""Independent discovery checks for ExactOptimalityP8 (own code; untrusted until Lean).

1. Newton refinement of the frozen system root from the seed midpoint (mpmath, 120 digits); the root must lie
   within the frozen half-width 1e-40 of the midpoint.
2. Orientation map to the completed P8 project's robust boxes: old (A,B,C,D) = (b,a,d,c); distance of the
   candidate centers msC(A,B,C,D) to P8R.msCenter (box half-width 1/400).
3. Stress (old orientation): 22 polynomial weights; exact sympy check of the identity
   sum w*sqd(W,G) - R^2*sum w - sum w*sqd(W-V,G-F) = 8wc f1o + 4wY f2o + 4wZ f3o + 4wW f4o + 4R g (dM1x - dM2x)
   (W with the fixed boundary coordinates, all other coordinates free symbols).
4. Positivity of the weights at the root.
"""
import json, sys
from pathlib import Path
import mpmath as mp
import sympy as sp

mp.mp.dps = 120
HERE = Path(__file__).resolve().parent
seed = json.loads((HERE.parent / 'handoff' / 'P8_ExactOptimality_handoff' / 'data' / 'exact_candidate_seed.json').read_text())
M = [sp.Rational(s) for s in seed['midpoint']]
HW = sp.Rational(seed['halfwidth'])
assert HW == sp.Rational(1, 10**40)
a, b, c, d, r = sp.symbols('a b c d r')
H = sp.Rational(1, 2)
h, k, u, v = H - 2*b, H - 2*a, H - c, H - d - r
SYS = [a**2 + b**2 - r**2, c**2 + h**2 - r**2, d**2 + k**2 - r**2, u**2 + v**2 - r**2, a*d*h*u - b*c*k*v]
# compare with seed equations (as data)
for e_s, e_m in zip(seed['equations'], SYS):
    assert sp.expand(sp.sympify(e_s, locals={'a': a, 'b': b, 'c': c, 'd': d, 'r': r}) - e_m) == 0
J = sp.Matrix([[sp.diff(e, x) for x in (a, b, c, d, r)] for e in SYS])
fs = sp.lambdify((a, b, c, d, r), SYS, 'mpmath'); Js = sp.lambdify((a, b, c, d, r), J, 'mpmath')
x = mp.matrix([mp.mpf(sp.Rational(m).p) / sp.Rational(m).q for m in M])
for _ in range(8):
    F = mp.matrix(fs(*x)); x = x - mp.lu_solve(mp.matrix(Js(*x)), F)
print('residual', mp.nstr(max(abs(t) for t in fs(*x)), 5))
dev = [abs(x[i] - mp.mpf(M[i].p) / M[i].q) for i in range(5)]
print('max |root - mid| =', mp.nstr(max(dev), 5), '(must be < 1e-40)')
assert max(dev) < mp.mpf(10) ** -40
for nm, xi in zip('abcdr', x): print(nm, mp.nstr(xi, 50))
A_, B_, C_, D_, R_ = x[1], x[0], x[3], x[2], x[4]
msCenter = [(0.208603, 0.155694), (0.791397, 0.155694), (0.208603, 0.844306), (0.791397, 0.844306),
            (0.179393, 0.5), (0.820607, 0.5), (0.5, 0.246782), (0.5, 0.753218)]
msC = [(A_, B_), (1 - A_, B_), (A_, 1 - B_), (1 - A_, 1 - B_), (C_, H), (1 - C_, H), (H, D_), (H, 1 - D_)]
md = max(max(abs(p[0] - q[0]), abs(p[1] - q[1])) for p, q in zip(msC, msCenter))
print('max |msC(b,a,d,c) - msCenter| =', mp.nstr(md, 5), ' (box half-width 0.0025)')
# ---- stress identity (old orientation), exact
A, B, C, D, R = sp.symbols('A B C D R')
h2A, h2B, hD = H - 2*A, H - 2*B, H - D
wc = R*h2A*h2B*hD; wY = B*R*h2A*hD; wZ = A*R*h2B*hD; wM = 2*B*C*h2A*hD; wW = A*D*R*h2B
Fc = [(A, B), (1 - A, B), (A, 1 - B), (1 - A, 1 - B), (C, H), (1 - C, H), (H, D), (H, 1 - D)]
G = [sp.symbols('g%dx g%dy' % (i, i)) for i in range(8)]
ys = sp.symbols('y0:4'); xs = sp.symbols('x4:8'); m1 = sp.symbols('m1x m1y'); m2 = sp.symbols('m2x m2y')
W = [(0, ys[0]), (0, ys[1]), (1, ys[2]), (1, ys[3]), (xs[0], 0), (xs[1], 0), (xs[2], 1), (xs[3], 1), m1, m2]
V = [(0, 2*B), (0, 1 - 2*B), (1, 2*B), (1, 1 - 2*B), (2*A, 0), (1 - 2*A, 0), (2*A, 1), (1 - 2*A, 1), (C + R, H), (1 - C - R, H)]
INC = [[(0, wc), (4, wY)], [(2, wc), (4, wY)], [(1, wc), (5, wY)], [(3, wc), (5, wY)],
       [(0, wc), (6, wZ)], [(1, wc), (6, wZ)], [(2, wc), (7, wZ)], [(3, wc), (7, wZ)],
       [(4, wM), (6, wW), (7, wW)], [(5, wM), (6, wW), (7, wW)]]
sqd = lambda p, q: (p[0] - q[0])**2 + (p[1] - q[1])**2
f1o = A**2 + B**2 - R**2; f2o = C**2 + h2B**2 - R**2; f3o = h2A**2 + D**2 - R**2; f4o = (C + R - H)**2 + hD**2 - R**2
go = B*C*h2A*hD - A*D*h2B*(H - C - R)
S = sum(w*sqd(W[j], G[i]) for j, lst in enumerate(INC) for i, w in lst)
Sw = sum(w for lst in INC for _, w in lst)
Q2 = sum(w*sqd((W[j][0] - V[j][0], W[j][1] - V[j][1]), (G[i][0] - Fc[i][0], G[i][1] - Fc[i][1])) for j, lst in enumerate(INC) for i, w in lst)
rhs = 8*wc*f1o + 4*wY*f2o + 4*wZ*f3o + 4*wW*f4o + 4*R*go*((m1[0] - (C + R)) - (m2[0] - (1 - C - R)))
diff = sp.expand(S - R**2*Sw - Q2 - rhs)
print('stress identity residual:', diff)
assert diff == 0
# g old vs new
gnew = SYS[4].subs({a: B, b: A, c: D, d: C, r: R}, simultaneous=True)
print('g_old - g_new(subst) =', sp.expand(go - gnew))
for nm, e, e2 in [('f1o', f1o, SYS[0]), ('f2o', f2o, SYS[2]), ('f3o', f3o, SYS[1]), ('f4o', f4o, SYS[3])]:
    print(nm, 'vs new:', sp.expand(e - e2.subs({a: B, b: A, c: D, d: C, r: R}, simultaneous=True)))
num = {A: A_, B: B_, C: C_, D: D_, R: R_}
for nm, w in [('wc', wc), ('wY', wY), ('wZ', wZ), ('wM', wM), ('wW', wW)]:
    print(nm, mp.nstr(sp.lambdify((A, B, C, D, R), w, 'mpmath')(A_, B_, C_, D_, R_), 8))
