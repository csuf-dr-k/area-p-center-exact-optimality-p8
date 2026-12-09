"""Tight-bracket certificate data (width 1e-30). Discovery only; Lean re-checks everything."""
import json
from fractions import Fraction as Fr
import sympy as sp, mpmath as mp
mp.mp.dps = 80
o = json.load(open('optimum_hp.json'))
Rs = Fr(sp.Rational(sp.Float(o['R'], 75)))
lo = Fr(int(Rs * 10**30), 10**30); hi = lo + Fr(1, 10**30)
assert lo < Rs < hi
print('lo =', lo, '\nhi =', hi, '\nR*-lo =', float(Rs-lo), ' hi-R* =', float(hi-Rs))
q = lambda k: Fr(round(Fr(sp.Rational(sp.Float(o[k], 75))) * 10**45), 10**45)
a,b,c,d = q('a'),q('b'),q('c'),q('d')
R = hi
I = [a*a+b*b-R*R, c*c+(2*b-Fr(1,2))**2-R*R, (2*a-Fr(1,2))**2+d*d-R*R, (c+R-Fr(1,2))**2+(Fr(1,2)-d)**2-R*R]
print('witness slacks', [float(x) for x in I]); assert all(x < 0 for x in I)
mu = [Fr(sp.Rational(sp.Float(m, 50))).limit_denominator(10**18) for m in o['mu']]
m1,m2,m3,m4 = mu
Aa, Ab, Ac, Ad = m1+4*m3, m1+4*m2, m2+m4, m3+m4
a0, b0, d0, g = m3/Aa, m2/Ab, m4/(2*Ad), m4/(2*Ac)
A_, B_, C_, D_, RR = sp.symbols('a b c d R')
h = [A_**2+B_**2-RR**2, C_**2+(2*B_-sp.Rational(1,2))**2-RR**2, (2*A_-sp.Rational(1,2))**2+D_**2-RR**2,
     (C_+RR-sp.Rational(1,2))**2+(sp.Rational(1,2)-D_)**2-RR**2]
S = lambda f: sp.Rational(f.numerator, f.denominator)
Phi = sum(S(m)*hk for m,hk in zip(mu,h))
sq = S(Aa)*(A_-S(a0))**2 + S(Ab)*(B_-S(b0))**2 + S(Ac)*(C_+S(g)*(2*RR-1))**2 + S(Ad)*(D_-S(d0))**2
qq = sp.expand(Phi - sq); assert set(qq.free_symbols) <= {RR}
L = sp.Rational(13,50); LO = S(lo)
print('q(L) =', float(qq.subs(RR,L)), ' q(lo) =', float(qq.subs(RR,LO)))
assert qq.subs(RR,L) > 0 and qq.subs(RR,LO) > 0 and sp.Poly(qq,RR).coeffs()[0] < 0
coef=[16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,-684913065984,309841625088]
P = lambda r: sum(cf*r**k for k,cf in enumerate(coef))
print('P(lo) sign', P(lo) > 0, float(P(lo)), ' P(hi) sign', P(hi) < 0, float(P(hi)))
assert P(lo) > 0 and P(hi) < 0
json.dump({'lo': str(lo), 'hi': str(hi), 'witness': [str(x) for x in (a,b,c,d)],
           'a0': str(a0), 'b0': str(b0), 'd0': str(d0), 'g': str(g)}, open('certdata2.json','w'), indent=1)
print(json.dumps(json.load(open('certdata2.json')), indent=1))
