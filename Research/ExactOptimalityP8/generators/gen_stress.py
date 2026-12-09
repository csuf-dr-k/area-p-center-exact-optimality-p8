"""Generate parts/E_stress.lean: the exact stress inequality S1 in the orientation of the completed p = 8 project
(own code, 2026-12-06).  Old variables (A, B, C, D, R) = (bS, aS, dS, cS, R8).

Weights (polynomial; all positive at the root):
  wc = R(1/2-2A)(1/2-2B)(1/2-D)  corner facility at each of its two side contacts (8)
  wY = B R(1/2-2A)(1/2-D)        side-middle facility 4/5 at its two side contacts (4)
  wZ = A R(1/2-2B)(1/2-D)        bottom/top facility 6/7 at its two side contacts (4)
  wM = 2BC(1/2-2A)(1/2-D)        side-middle facility at its triple point (2)
  wW = ADR(1/2-2B)               bottom/top facilities at both triple points (4)
Identity (checked here exactly, then by `linear_combination` in Lean):
  sum w sqd(W,G) - R^2 sum w - sum w sqd(W-V, G-F)
    = 8 wc f1o + 4 wY f2o + 4 wZ f3o + 4 wW f4o + 4 R g (dM1x - dM2x).
"""
import os
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
aS, bS, cS, dS, R8, s = sp.symbols('aS bS cS dS R8 s')
A, B, C, D, R = bS, aS, dS, cS, R8
H = sp.Rational(1, 2)
LT = {aS: 'aS', bS: 'bS', cS: 'cS', dS: 'dS', R8: 'R8'}
wc_t = 'R8 * (1 / 2 - 2 * bS) * (1 / 2 - 2 * aS) * (1 / 2 - cS)'
wY_t = 'aS * R8 * (1 / 2 - 2 * bS) * (1 / 2 - cS)'
wZ_t = 'bS * R8 * (1 / 2 - 2 * aS) * (1 / 2 - cS)'
wM_t = '2 * aS * dS * (1 / 2 - 2 * bS) * (1 / 2 - cS)'
wW_t = 'bS * cS * R8 * (1 / 2 - 2 * aS)'
loc = {'aS': aS, 'bS': bS, 'cS': cS, 'dS': dS, 'R8': R8}
W5 = {nm: sp.sympify(t, locals=loc) for nm, t in [('wc', wc_t), ('wY', wY_t), ('wZ', wZ_t), ('wM', wM_t), ('wW', wW_t)]}
WT = {'wc': wc_t, 'wY': wY_t, 'wZ': wZ_t, 'wM': wM_t, 'wW': wW_t}
assert sp.expand(W5['wc'] - R*(H - 2*A)*(H - 2*B)*(H - D)) == 0
assert sp.expand(W5['wY'] - B*R*(H - 2*A)*(H - D)) == 0
assert sp.expand(W5['wZ'] - A*R*(H - 2*B)*(H - D)) == 0
assert sp.expand(W5['wM'] - 2*B*C*(H - 2*A)*(H - D)) == 0
assert sp.expand(W5['wW'] - A*D*R*(H - 2*B)) == 0
# candidate centers (old orientation) and contacts
Fc = [(A, B), (1 - A, B), (A, 1 - B), (1 - A, 1 - B), (C, H), (1 - C, H), (H, D), (H, 1 - D)]
Ft = ['(bS, aS)', '(1 - bS, aS)', '(bS, 1 - aS)', '(1 - bS, 1 - aS)', '(dS, 1 / 2)', '(1 - dS, 1 / 2)', '(1 / 2, cS)', '(1 / 2, 1 - cS)']
Gs = [sp.symbols('G%dx G%dy' % (i, i)) for i in range(8)]
Gt = ['(G %d)' % i for i in range(8)]
ys = sp.symbols('y0 y1 y2 y3'); xs = sp.symbols('x4 x5 x6 x7'); m1 = sp.symbols('m1x m1y'); m2 = sp.symbols('m2x m2y')
Wsym = [(0, ys[0]), (0, ys[1]), (1, ys[2]), (1, ys[3]), (xs[0], 0), (xs[1], 0), (xs[2], 1), (xs[3], 1), m1, m2]
Wt = ['(0, y0)', '(0, y1)', '(1, y2)', '(1, y3)', '(x4, 0)', '(x5, 0)', '(x6, 1)', '(x7, 1)', 'm1', 'm2']
Wc = [('0', 'y0'), ('0', 'y1'), ('1', 'y2'), ('1', 'y3'), ('x4', '0'), ('x5', '0'), ('x6', '1'), ('x7', '1'), ('m1.1', 'm1.2'), ('m2.1', 'm2.2')]
V = [(0, 2*B), (0, 1 - 2*B), (1, 2*B), (1, 1 - 2*B), (2*A, 0), (1 - 2*A, 0), (2*A, 1), (1 - 2*A, 1), (C + R, H), (1 - C - R, H)]
Vt = [('0', '2 * aS'), ('0', '1 - 2 * aS'), ('1', '2 * aS'), ('1', '1 - 2 * aS'), ('2 * bS', '0'), ('1 - 2 * bS', '0'),
      ('2 * bS', '1'), ('1 - 2 * bS', '1'), ('dS + R8', '1 / 2'), ('1 - dS - R8', '1 / 2')]
INC = [[(0, 'wc'), (4, 'wY')], [(2, 'wc'), (4, 'wY')], [(1, 'wc'), (5, 'wY')], [(3, 'wc'), (5, 'wY')],
       [(0, 'wc'), (6, 'wZ')], [(1, 'wc'), (6, 'wZ')], [(2, 'wc'), (7, 'wZ')], [(3, 'wc'), (7, 'wZ')],
       [(4, 'wM'), (6, 'wW'), (7, 'wW')], [(5, 'wM'), (6, 'wW'), (7, 'wW')]]
E = [(j, i, wn) for j, lst in enumerate(INC) for i, wn in lst]
assert len(E) == 22
sqd = lambda p, q: (p[0] - q[0])**2 + (p[1] - q[1])**2
f1o = A**2 + B**2 - R**2; f2o = C**2 + (H - 2*B)**2 - R**2; f3o = (H - 2*A)**2 + D**2 - R**2
f4o = (C + R - H)**2 + (H - D)**2 - R**2; go = B*C*(H - 2*A)*(H - D) - A*D*(H - 2*B)*(H - C - R)
# Lean hypotheses: hf1 = f1o, hf3 = f2o, hf2 = f3o, hf4 = f4o, hg0 = go (as polynomials in aS..R8)
hf = {'hf1': aS**2 + bS**2 - R8**2, 'hf2': cS**2 + (H - 2*bS)**2 - R8**2, 'hf3': dS**2 + (H - 2*aS)**2 - R8**2,
      'hf4': (H - cS)**2 + (H - dS - R8)**2 - R8**2,
      'hg0': aS*dS*(H - 2*bS)*(H - cS) - bS*cS*(H - 2*aS)*(H - dS - R8)}
assert sp.expand(hf['hf1'] - f1o) == 0 and sp.expand(hf['hf3'] - f2o) == 0 and sp.expand(hf['hf2'] - f3o) == 0
assert sp.expand(hf['hf4'] - f4o) == 0 and sp.expand(hf['hg0'] - go) == 0
LHS = sum(W5[wn]*sqd(Wsym[j], Gs[i]) for j, i, wn in E)
Sw = sum(W5[wn] for _, _, wn in E)
Qs = sum(W5[wn]*sqd((Wsym[j][0] - V[j][0], Wsym[j][1] - V[j][1]), (Gs[i][0] - Fc[i][0], Gs[i][1] - Fc[i][1])) for j, i, wn in E)
coef = {'hf1': 8*W5['wc'], 'hf3': 4*W5['wY'], 'hf2': 4*W5['wZ'], 'hf4': 4*W5['wW'],
        'hg0': 4*R*((m1[0] - (C + R)) - (m2[0] - (1 - C - R)))}
res = sp.expand(LHS - R**2*Sw - Qs - sum(coef[k]*hf[k] for k in coef))
assert res == 0, res
print('identity OK')
# ---------------- Lean text
def wterm(j, i, wn): return '(%s) * PC.sqd %s %s' % (WT[wn], Wt[j], Gt[i])
def qterm(j, i, wn):
    wx, wy = Wc[j]; vx, vy = Vt[j]; fx, fy = Ft[i][1:-1].split(', ')
    return '(%s) * ((%s - (%s) - ((G %d).1 - (%s))) ^ 2 + (%s - (%s) - ((G %d).2 - (%s))) ^ 2)' % (
        WT[wn], wx, vx, i, fx, wy, vy, i, fy)
SW = '(8 * (%s) + 4 * (%s) + 4 * (%s) + 2 * (%s) + 4 * (%s))' % (wc_t, wY_t, wZ_t, wM_t, wW_t)
assert sp.expand(sp.sympify(SW, locals=loc) - Sw) == 0
hyp = {}
for j, i, wn in E: hyp[(j, i)] = 'h%d_%d' % (j, i)
L = []
w = L.append
w('''/-!
# G1: the exact equilibrium stress (orientation of the completed p = 8 project)

Old variables `(A, B, C, D, R) = (b*, a*, d*, c*, R8)`; candidate centers `P8F.msC A B C D`; ten weighted contact
points: the side points `(0, 2B)`, `(0, 1-2B)`, `(1, 2B)`, `(1, 1-2B)` (owners: a corner facility and the side
facility `4`/`5`), `(2A, 0)`, `(1-2A, 0)`, `(2A, 1)`, `(1-2A, 1)` (a corner facility and the bottom/top facility
`6`/`7`) and the triple points `(C+R, 1/2)`, `(1-C-R, 1/2)` (owners `4, 6, 7` and `5, 6, 7`).  The corner points
carry weight zero.  Twenty-two positive polynomial weights `wc, wY, wZ, wM, wW` (own derivation) are in equilibrium
at every center and, in its free coordinates, at every contact point; the triple-point equations hold modulo `g`.
Consequently, for ANY centers `G` and ANY moving contact points with the fixed boundary coordinates,
`Σ w sqd(W, G) = R² Σ w + Σ w ‖(W - V) - (G - F)‖²` (an exact identity modulo `f1 … f4, g`), so the 22 contact
inequalities `sqd ≤ s` force `R8² ≤ s` (theorem `S1`).  Generated by `generators/gen_stress.py`.
-/

namespace P8E

lemma h2a_pos : 0 < 1 / 2 - 2 * aS := by linarith [aS_bd.2]
lemma h2b_pos : 0 < 1 / 2 - 2 * bS := by linarith [bS_bd.2]
lemma hc_pos : 0 < 1 / 2 - cS := by linarith [cS_bd.2]
lemma aS_pos : 0 < aS := by linarith [aS_bd.1]
lemma bS_pos : 0 < bS := by linarith [bS_bd.1]
lemma cS_pos : 0 < cS := by linarith [cS_bd.1]
lemma dS_pos : 0 < dS := by linarith [dS_bd.1]
''')
w('lemma wc_pos : 0 < %s :=\n  mul_pos (mul_pos (mul_pos R8_pos h2b_pos) h2a_pos) hc_pos' % wc_t)
w('lemma wY_pos : 0 < %s :=\n  mul_pos (mul_pos (mul_pos aS_pos R8_pos) h2b_pos) hc_pos' % wY_t)
w('lemma wZ_pos : 0 < %s :=\n  mul_pos (mul_pos (mul_pos bS_pos R8_pos) h2a_pos) hc_pos' % wZ_t)
w('lemma wM_pos : 0 < %s :=\n  mul_pos (mul_pos (mul_pos (mul_pos two_pos aS_pos) dS_pos) h2b_pos) hc_pos' % wM_t)
w('lemma wW_pos : 0 < %s :=\n  mul_pos (mul_pos (mul_pos bS_pos cS_pos) R8_pos) h2a_pos' % wW_t)
w('')
args = '(G : Fin 8 → PC.Pt) (y0 y1 y2 y3 x4 x5 x6 x7 : ℝ) (m1 m2 : PC.Pt)'
w('/-- The stress identity: weighted contact distances = `R8² Σ w` + a weighted sum of squares. -/')
w('lemma stress_id %s :\n    %s\n    = R8 ^ 2 * %s\n    + (%s) := by' % (args, '\n    + '.join(wterm(*e) for e in E), SW, '\n    + '.join(qterm(*e) for e in E)))
w('  simp only [PC.sqd]')
w('  linear_combination (8 * (%s)) * hf1 + (4 * (%s)) * hf3 + (4 * (%s)) * hf2 + (4 * (%s)) * hf4\n'
  '    + (4 * R8 * ((m1.1 - (dS + R8)) - (m2.1 - (1 - dS - R8)))) * hg0' % (wc_t, wY_t, wZ_t, wW_t))
w('')
w('/-- **S1.**  If moving contact points with the fixed boundary coordinates satisfy the 22 weighted contact\n'
  'inequalities `sqd ≤ s` for arbitrary centers `G`, then `R8 ^ 2 ≤ s`. -/')
hyps = ' '.join('(%s : PC.sqd %s %s ≤ s)' % (hyp[(j, i)], Wt[j], Gt[i]) for j, i, wn in E)
w('theorem S1 %s (s : ℝ)\n    %s :\n    R8 ^ 2 ≤ s := by' % (args, hyps))
w('  have key := stress_id G y0 y1 y2 y3 x4 x5 x6 x7 m1 m2')
qn = ' '.join('(mul_nonneg %s_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))' % wn for j, i, wn in E)
# nonneg of Qsum via chained add_nonneg
def chain(fn, items):
    t = items[0]
    for it in items[1:]: t = '(%s %s %s)' % (fn, t, it)
    return t
w('  have hQ : 0 ≤ %s :=\n    %s' % ('(%s)' % ' + '.join(qterm(*e) for e in E),
                                   chain('add_nonneg', ['(mul_nonneg %s_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))' % wn for j, i, wn in E])))
w('  have hS : %s ≤ %s :=\n    %s' % (' + '.join(wterm(*e) for e in E), ' + '.join('(%s) * s' % WT[wn] for j, i, wn in E),
                                    chain('add_le_add', ['(mul_le_mul_of_nonneg_left %s %s_pos.le)' % (hyp[(j, i)], wn) for j, i, wn in E])))
w('  have hSw : 0 < %s := by\n    linarith [wc_pos, wY_pos, wZ_pos, wM_pos, wW_pos]' % SW)
w('  have h3 : R8 ^ 2 * %s ≤ s * %s := by\n    have e : %s = s * %s := by ring\n    linarith' % (SW, SW, ' + '.join('(%s) * s' % WT[wn] for j, i, wn in E), SW))
w('  exact le_of_mul_le_mul_right h3 hSw')
w('\nend P8E\n')
open(os.path.join(HERE, '..', 'parts', 'E_stress.lean'), 'w').write('\n'.join(L))
print('wrote parts/E_stress.lean', sum(len(x) for x in L), 'bytes')
