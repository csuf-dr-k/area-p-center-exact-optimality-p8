# Exact check (own code): f_i(alpha(r),beta(r),gamma(r),delta(r),r) == 0 mod P28 over Q; numeric match with the seed.
import pickle, json, sympy as sp
from sympy import QQ
r = sp.symbols('r')
H = sp.Rational(1,2)
co = [16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,
      1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,
      25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,
      -684913065984,309841625088]
M = sp.Poly(list(reversed(co)), r, domain=QQ)
rec = pickle.load(open('shape_rec.pkl','rb'))
A,B,C,D = [sp.Poly(list(reversed([sp.Rational(q.numerator,q.denominator) for q in row])), r, domain=QQ) for row in rec]
R = sp.Poly(r, r, domain=QQ); h = sp.Poly(H, r, domain=QQ)
f1 = A**2+B**2-R**2; f2 = C**2+(h-2*B)**2-R**2; f3 = D**2+(h-2*A)**2-R**2
f4 = (h-C)**2+(h-D-R)**2-R**2; g0 = A*D*(h-2*B)*(h-C) - B*C*(h-2*A)*(h-D-R)
for name,f in [('f1',f1),('f2',f2),('f3',f3),('f4',f4),('g0',g0)]:
    q, rem = f.div(M)
    print(name, 'deg', f.degree(), 'rem zero', rem.is_zero, 'quot deg', q.degree())
lit = json.load(open('/home/pkalczynski/lean-proofs/MathResearch/Research/ExactOptimalityP8/handoff/P8_ExactOptimality_handoff/data/literature_p8_polynomial.json'))
print('lit keys', list(lit.keys()))
import mpmath as mp
mp.mp.dps = 120
rho = mp.findroot(lambda x: sum(cc*x**k for k,cc in enumerate(co)), mp.mpf('0.2603001058865249'))
seed = json.load(open('/home/pkalczynski/lean-proofs/MathResearch/Research/ExactOptimalityP8/handoff/P8_ExactOptimality_handoff/data/exact_candidate_seed.json'))
print('seed keys', list(seed.keys()))
for nm,P in zip('abcd',(A,B,C,D)):
    v = sum(mp.mpf(cf.p)/cf.q*rho**k for (k,),cf in P.terms())
    print(nm, mp.nstr(v, 45))
print('r', mp.nstr(rho, 45))
