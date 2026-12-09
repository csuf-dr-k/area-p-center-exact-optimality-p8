# Exploration: eliminate a,b,c,d from the P8 system by explicit resultant steps.
import time, sympy as sp
a,b,c,d,r = sp.symbols('a b c d r')
H = sp.Rational(1,2)
f1 = a**2+b**2-r**2
f2 = c**2+(H-2*b)**2-r**2
f3 = d**2+(H-2*a)**2-r**2
f4 = (H-c)**2+(H-d-r)**2-r**2
g0 = a*d*(H-2*b)*(H-c) - b*c*(H-2*a)*(H-d-r)
t=time.time()
P = sp.Poly(g0, d)
L, mK = P.all_coeffs()   # g0 = L*d + mK
L = sp.expand(L); K = sp.expand(-mK)
E3 = sp.expand(L**2*f3 - (L*d+K)*g0)
E4 = sp.expand(L**2*f4 + sp.Poly(sp.expand(L**2*f4),d).as_expr()*0)  # placeholder
# compute E4: substitute d = K/L, times L^2
E4 = sp.expand(sp.together(f4.subs(d, K/L)*L**2))
E4 = sp.expand(sp.cancel(E4))
assert sp.Poly(E3, d).degree() <= 0
print('E3 terms', len(E3.as_ordered_terms()), 'E4 terms', len(E4.as_ordered_terms()), time.time()-t)
gam = r**2-(H-2*b)**2
def redc(e):
    p = sp.Poly(e, c); res0 = 0; res1 = 0
    for (k,), co in p.terms():
        q, s = divmod(k, 2)
        term = co*gam**q
        if s == 0: res0 += term
        else: res1 += term
    return sp.expand(res0), sp.expand(res1)
e30,e31 = redc(E3); e40,e41 = redc(E4)
R1 = sp.expand(e30*e41-e40*e31)
R2 = sp.expand(e30**2-gam*e31**2)
print('R1 deg a', sp.Poly(R1,a).degree(), 'R2 deg a', sp.Poly(R2,a).degree(), time.time()-t)
alp = r**2-b**2
def reda(e):
    p = sp.Poly(e, a); res0 = 0; res1 = 0
    for (k,), co in p.terms():
        q, s = divmod(k, 2)
        term = co*alp**q
        if s == 0: res0 += term
        else: res1 += term
    return sp.expand(res0), sp.expand(res1)
r10,r11 = reda(R1); r20,r21 = reda(R2)
S1 = sp.expand(r10*r21-r20*r11)
S2 = sp.expand(r10**2-alp*r11**2)
print('S1 deg b,r', sp.Poly(S1,b).degree(), sp.Poly(S1,r).degree(), 'S2', sp.Poly(S2,b).degree(), sp.Poly(S2,r).degree(), time.time()-t)
import pickle
pickle.dump((S1,S2), open('/tmp/claude-1001/s/591239925156/scratchpad/bridge/S.pkl','wb'))
