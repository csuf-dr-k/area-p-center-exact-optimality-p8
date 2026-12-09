"""Exact-rational certificate data for the Lean family proof (discovery; Lean re-checks everything)."""
import json
from fractions import Fraction as Fr
import sympy as sp
o = json.load(open('optimum_hp.json'))
def rat(s, digits): return Fr(sp.Rational(sp.Float(s, 80)).limit_denominator(10**digits))
lo, hi = Fr(260300105886, 10**12), Fr(260300105887, 10**12)
# 1. rational member at R = hi
a,b,c,d = (Fr(round(Fr(sp.Rational(sp.Float(o[k],80))) * 10**20), 10**20) for k in 'abcd')
R = hi
I = [a*a+b*b-R*R, c*c+(2*b-Fr(1,2))**2-R*R, (2*a-Fr(1,2))**2+d*d-R*R, (c+R-Fr(1,2))**2+(Fr(1,2)-d)**2-R*R]
print('witness', a, b, c, d, '\n slacks (must be <0):', [float(x) for x in I])
assert all(x < 0 for x in I)
# 2. Lagrangian lower-bound certificate
mu = [Fr(sp.Rational(sp.Float(m, 50))).limit_denominator(10**15) for m in o['mu']]
m1,m2,m3,m4 = mu
Aa, Ab, Ac, Ad = m1+4*m3, m1+4*m2, m2+m4, m3+m4
a0, b0, d0 = m3/Aa, m2/Ab, m4/(2*Ad)
g = m4/(2*Ac)          # c-square: Ac*(c + g*(2R-1))^2
A_, B_, C_, D_, RR = sp.symbols('a b c d R')
h = [A_**2+B_**2-RR**2, C_**2+(2*B_-sp.Rational(1,2))**2-RR**2, (2*A_-sp.Rational(1,2))**2+D_**2-RR**2,
     (C_+RR-sp.Rational(1,2))**2+(sp.Rational(1,2)-D_)**2-RR**2]
S = lambda f: sp.Rational(f.numerator, f.denominator)
Phi = sum(S(m)*hk for m,hk in zip(mu,h))
sq = S(Aa)*(A_-S(a0))**2 + S(Ab)*(B_-S(b0))**2 + S(Ac)*(C_+S(g)*(2*RR-1))**2 + S(Ad)*(D_-S(d0))**2
q = sp.expand(Phi - sq)
assert set(q.free_symbols) <= {RR}, q.free_symbols
qp = sp.Poly(q, RR)
L = sp.Rational(13,50); LO = S(lo)
qL, qlo = q.subs(RR,L), q.subs(RR,LO)
kap = -qp.coeffs()[0]
print('mu~', [str(m) for m in mu]); print('q(R) =', qp.as_expr())
print('q(L) =', float(qL), ' q(lo) =', float(qlo), ' kappa =', float(kap))
assert qL > 0 and qlo > 0 and kap > 0
# identity: q(R) = ((LO-R) qL + (R-L) qlo)/(LO-L) + kap (LO-R)(R-L)
chk = sp.expand(q - (((LO-RR)*qL + (RR-L)*qlo)/(LO-L) + kap*(LO-RR)*(RR-L)))
print('certificate identity residual:', chk)
json.dump({'witness': [str(x) for x in (a,b,c,d)], 'R_hi': str(hi), 'lo': str(lo),
           'mu': [str(m) for m in mu], 'a0': str(a0), 'b0': str(b0), 'd0': str(d0), 'g': str(g),
           'Aa': str(Aa), 'Ab': str(Ab), 'Ac': str(Ac), 'Ad': str(Ad)}, open('certdata.json','w'), indent=1)
