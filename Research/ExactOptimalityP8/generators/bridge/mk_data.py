# Generate scratch Lean timing test for the shape identities (own code).
import pickle, json, sympy as sp, sys
from sympy import QQ, ZZ
from math import lcm
r = sp.symbols('r')
co = [16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,
      1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,
      25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,
      -684913065984,309841625088]
lit = json.load(open('/home/pkalczynski/lean-proofs/MathResearch/Research/ExactOptimalityP8/handoff/P8_ExactOptimality_handoff/data/literature_p8_polynomial.json'))
assert [int(x) for x in lit['coefficients_ascending']] == co, 'literature mismatch'
print('literature coefficients match; interval', lit['interval'], 'root_count', lit['root_count'])
M = sp.Poly(list(reversed(co)), r, domain=ZZ)
rec = pickle.load(open('shape_rec.pkl','rb'))
Dn = 1
for row in rec:
    for q in row: Dn = lcm(Dn, q.denominator)
print('common denominator digits', len(str(Dn)))
ints = [[int(q*Dn) for q in row] for row in rec]
A,B,C,Dd = [sp.Poly(list(reversed(row)), r, domain=ZZ) for row in ints]
R = sp.Poly(r, r, domain=ZZ); DD = sp.Poly(Dn, r, domain=ZZ)
nums = {
 'f1': A**2 + B**2 - DD**2*R**2,
 'f2': 4*C**2 + (DD-4*B)**2 - 4*DD**2*R**2,
 'f3': 4*Dd**2 + (DD-4*A)**2 - 4*DD**2*R**2,
 'f4': (DD-2*C)**2 + (DD-2*Dd-2*DD*R)**2 - 4*DD**2*R**2,
 'g0': A*Dd*(DD-4*B)*(DD-2*C) - B*C*(DD-4*A)*(DD-2*Dd-2*DD*R),
}
quots = {}
for k,v in nums.items():
    q, rem = v.pdiv(M) if False else (None, None)
    qq, rr = sp.Poly(v, r, domain=QQ).div(sp.Poly(M, r, domain=QQ))
    assert rr.is_zero
    den = 1
    for cf in qq.all_coeffs(): den = lcm(den, int(sp.Rational(cf).q))
    quots[k] = (den, [int(sp.Rational(cf)*den) for cf in reversed(qq.all_coeffs())])
    print(k, 'num deg', v.degree(), 'quot deg', qq.degree(), 'quot den digits', len(str(den)), 'max coef digits', max(len(str(abs(x))) for x in quots[k][1]))
pickle.dump(dict(Dn=Dn, ints=ints, quots=quots), open('bridge_data.pkl','wb'))
def poly(cs):
    terms = []
    for k,c in enumerate(cs):
        if c == 0: continue
        t = f'({c} : ℝ)' if k == 0 else (f'({c} : ℝ) * r' if k == 1 else f'({c} : ℝ) * r ^ {k}')
        terms.append(t)
    return ' + '.join(terms)
which = sys.argv[1:] or ['f1']
out = ['import Mathlib', '', 'namespace BT', '']
out.append('noncomputable def P28 (r : ℝ) : ℝ := ' + poly(co))
for nm,row in zip(['pA','pB','pC','pD'], ints):
    out.append(f'noncomputable def {nm} (r : ℝ) : ℝ := ' + poly(row))
out.append(f'noncomputable def DN : ℝ := {Dn}')
expr = {
 'f1': 'pA r ^ 2 + pB r ^ 2 - DN ^ 2 * r ^ 2',
 'f2': '4 * pC r ^ 2 + (DN - 4 * pB r) ^ 2 - 4 * DN ^ 2 * r ^ 2',
 'f3': '4 * pD r ^ 2 + (DN - 4 * pA r) ^ 2 - 4 * DN ^ 2 * r ^ 2',
 'f4': '(DN - 2 * pC r) ^ 2 + (DN - 2 * pD r - 2 * DN * r) ^ 2 - 4 * DN ^ 2 * r ^ 2',
 'g0': 'pA r * pD r * (DN - 4 * pB r) * (DN - 2 * pC r) - pB r * pC r * (DN - 4 * pA r) * (DN - 2 * pD r - 2 * DN * r)',
}
for k in which:
    den, qc = quots[k]
    out.append('')
    out.append(f'theorem id_{k} (r : ℝ) : ({den} : ℝ) * ({expr[k]}) = ({poly(qc)}) * P28 r := by')
    used = [n for n in ['pA','pB','pC','pD'] if n in expr[k]]
    out.append('  unfold P28 ' + ' '.join(used) + ' DN')
    out.append('  ring')
out += ['', 'end BT', '']
open('T_' + '_'.join(which) + '.lean','w').write('\n'.join(out))
print('wrote', 'T_' + '_'.join(which) + '.lean')
