#!/usr/bin/env python3
"""Rational interval checks for the candidate, not a global proof or Lean check."""
from interval import *
import json, pathlib
H=S.Rational(1,2); a,b,c,d,r=S.symbols('a b c d r'); X=(a,b,c,d,r)
h=H-2*b; k=H-2*a; u=H-c; v=H-d-r
f=[a*a+b*b-r*r,c*c+h*h-r*r,d*d+k*k-r*r,u*u+v*v-r*r]
g=a*d*h*u-b*c*k*v
F=f+[g]; J=S.Matrix(F).jacobian(X)
# Frozen exact rational midpoint; numerical discovery is not needed for replay.
mid=list(map(Q,['3892359894466132844129150406717775580146988581922347833599569455269667095384589/25000000000000000000000000000000000000000000000000000000000000000000000000000000', '162971446989867964271922551722102522767689576589445566220062748177855245921283/781250000000000000000000000000000000000000000000000000000000000000000000000000', '493564376461524971911472484567175483105400739471422484742548921430751541740811/2000000000000000000000000000000000000000000000000000000000000000000000000000000', '17939330303642032658504922529494120043602253734054616846745483265132641181396511/100000000000000000000000000000000000000000000000000000000000000000000000000000000', '26030010588652494367050864655163060377584407105988691790762263654205796133745859/100000000000000000000000000000000000000000000000000000000000000000000000000000000'])); eps=Q(1,10**40)
box={x:I(m-eps,m+eps) for x,m in zip(X,mid)}; M={x:iv(m) for x,m in zip(X,mid)}
def ev(e,B=box):
    e=S.sympify(e)
    if e.is_Rational:return iv(e)
    if e in B:return B[e]
    if e.is_Add:return sum((ev(w,B) for w in e.args),iv(0))
    if e.is_Mul:
        out=iv(1)
        for w in e.args:out*=ev(w,B)
        return out
    if e.is_Pow and e.exp.is_Integer:return ev(e.base,B)**int(e.exp)
    raise ValueError(e)
B=J.subs(dict(zip(X,map(lambda x:S.Rational(x.numerator,x.denominator),mid)))).inv(); B=[[Q(str(B[i,j])) for j in range(5)] for i in range(5)]
JB=[[ev(J[i,j]) for j in range(5)] for i in range(5)]
q=max(sum((iv(int(i==j))-sum((B[i][l]*JB[l][j] for l in range(5)),iv(0))).absmax() for j in range(5)) for i in range(5))
res=max(sum((B[i][j]*ev(F[j],M) for j in range(5)),iv(0)).absmax() for i in range(5))
assert q<1 and res+q*eps<eps
print('ROOT contraction q <=',float(q),'correction <=',float(res))
for x,m in zip(X,mid):print(x, str(m))
# Archived order; symmetry images explicitly included.
C=[(1-c,H),(H,1-d),(c,H),(1-a,1-b),(1-a,b),(a,1-b),(H,d),(a,b)]
V=[(0,0),(0,2*b),(0,1-2*b),(0,1),(2*a,0),(2*a,1),(H,d+r),(H,1-d-r),(1-2*a,0),(1-2*a,1),(1,0),(1,2*b),(1,1-2*b),(1,1)]
inc=[[7],[2,7],[2,5],[5],[6,7],[1,5],[0,2,6],[0,1,2],[4,6],[1,3],[4],[0,4],[0,3],[3]]
def sub(x,y):return tuple(i-j for i,j in zip(x,y))
def dot(x,y):return sum(i*j for i,j in zip(x,y))
def norm(x):return dot(x,x)
def orient(x,y,z):
    p,w=sub(y,x),sub(z,x); return p[0]*w[1]-p[1]*w[0]
monoms=sorted(set().union(*(S.Poly(e,*X).monoms() for e in f))); A=S.Matrix([[S.Poly(e,*X).coeff_monomial(m) for e in f] for m in monoms])
for j,owners in enumerate(inc):
    for i in owners:
        P=S.Poly(norm(sub(V[j],C[i]))-r*r,*X); assert set(P.monoms())<=set(monoms) or P.is_zero
        w=A.gauss_jordan_solve(S.Matrix([P.coeff_monomial(m) for m in monoms]))[0]; assert S.expand(P.as_expr()-sum(x*y for x,y in zip(w,f)))==0
# Four noncritical circumcenters.
def circum(i,j,l):
    x,y,z=C[i],C[j],C[l]; aa,bb=sub(y,x),sub(z,x); z1=(norm(y)-norm(x))/2; z2=(norm(z)-norm(x))/2; det=aa[0]*bb[1]-aa[1]*bb[0]; assert ev(det).lo*ev(det).hi>0
    return ((z1*bb[1]-aa[1]*z2)/det,(aa[0]*z2-z1*bb[0])/det)
for i,j,l in [(2,6,7),(1,2,5),(0,4,6),(0,1,3)]:V.append(circum(i,j,l));inc.append([i,j,l])
# CCW cell orders fixed from archived topology.
P=[[17,7,6,16,11,12],[15,7,17,9,5],[15,2,1,14,6,7],[17,12,13,9],[16,8,10,11],[15,5,3,2],[14,4,8,16,6],[14,1,0,4]]
for z in C+V:
    for x in z:
        if S.sympify(x) not in (0,1):assert ev(x).lo>0 and ev(x).hi<1
for j,owners in enumerate(inc):
    for i in owners:
        if j>=14:assert ev(r*r-norm(sub(V[j],C[i]))).lo>0
    for i in set(range(8))-set(owners):assert ev(norm(sub(V[j],C[i]))-norm(sub(V[j],C[owners[0]]))).lo>0
for i,cell in enumerate(P):
    for j,l in zip(cell,cell[1:]+cell[:1]):
        assert i in inc[j] and i in inc[l]
        for w in set(cell)-{j,l}:assert ev(orient(V[j],V[l],V[w])).lo>0
        if any(S.sympify(V[j][kk])==S.sympify(V[l][kk])==q0 for kk in range(2) for q0 in (0,1)):assert ev(orient(V[j],V[l],(H,H))).lo>0
        else:
            others=(set(inc[j])&set(inc[l]))-{i};assert len(others)==1
            assert ev(orient(V[j],V[l],C[i])).lo>0
print('COVERAGE: exact contact equations, convex cells, strict noncontacts PASS')
# Explicit positive equilibrium stress (corner-contact weights zero).
W=b*c/(h*u); Y=b/h; Z=a/k; T=2*Z*d/r
for x in [a,b,c,d,r,h,k,u,v,W,Y,Z,T]:assert ev(x).lo>0
L={}
for j,owners in enumerate(inc[:14]):
    for i in owners:
        if len(owners)==1:L[j,i]=S.Integer(0)
        elif j in (6,7):L[j,i]=T if i in (1,6) else W
        elif i in (3,4,5,7):L[j,i]=S.Integer(1)
        else:L[j,i]=Y if i in (0,2) else Z
# Show equilibrium in center coordinates and free contact coordinates modulo g.
def zero_mod_g(e):
    num=S.fraction(S.cancel(e))[0]; return S.reduced(num,[g],*X)[1]==0
for i in range(8):
    for kk in range(2):assert zero_mod_g(sum(L[j,i]*(C[i][kk]-V[j][kk]) for j in range(14) if i in inc[j]))
for j in range(14):
    for kk in range(2):
        if S.sympify(V[j][kk]) not in (0,1):assert zero_mod_g(sum(L[j,i]*(V[j][kk]-C[i][kk]) for i in inc[j]))
print('STRESS: all equilibrium equations exact modulo stationarity; 22 positive edges and 4 zero corner weights')
# Uniform preservation of the critical incidence topology. Work relative to exact contact point.
def move_check(eta):
    D=[(I(-eta,eta),I(-eta,eta)) for i in range(8)]
    ci=[tuple(ev(x) for x in z) for z in C]; vv=[tuple(ev(x) for x in z) for z in V[:14]]
    cp=[tuple(x+y for x,y in zip(z,w)) for z,w in zip(ci,D)]
    for j,owners in enumerate(inc[:14]):
        i=owners[0]; free=[kk for kk in range(2) if S.sympify(V[j][kk]) not in (0,1)]
        def delta(n):return -2*dot(sub(vv[j],ci[n]),D[n])+sum(x**2 for x in D[n])
        rows=[tuple(2*x for x in sub(cp[l],cp[i])) for l in owners[1:]]; rhs=[delta(l)-delta(i) for l in owners[1:]]
        z=[iv(0),iv(0)]
        try:
            if len(free)==1:z[free[0]]=rhs[0]/rows[0][free[0]]
            if len(free)==2:
                aa,bb=rows; det=aa[0]*bb[1]-aa[1]*bb[0]; z=[(rhs[0]*bb[1]-aa[1]*rhs[1])/det,(aa[0]*rhs[1]-rhs[0]*bb[0])/det]
        except AssertionError:return False
        point=tuple(x+y for x,y in zip(vv[j],z))
        if any(point[kk].lo<=0 or point[kk].hi>=1 for kk in free):return False
        for l in set(range(8))-set(owners):
            gap=ev(norm(sub(V[j],C[l]))-norm(sub(V[j],C[i])))
            # Relative-distance gap: displacement plus witness shift; cancellation of |z|^2.
            if (gap+delta(l)-delta(i)+2*dot(z,sub(cp[i],cp[l]))).lo<=0:return False
    return True
eta=next((Q(1,n) for n in [100,200,400,800,1600,3200,6400,12800] if move_check(Q(1,n))),None)
assert eta is not None
print('LOCAL: moving-witness incidence verified for coordinatewise eta =',eta)
# Literature polynomial root count; not an algebraic identity of this system unless proved separately.
data=json.loads((pathlib.Path(__file__).resolve().parents[1]/'data/literature_p8_polynomial.json').read_text()); pol=S.Poly(sum(x*r**i for i,x in enumerate(data['coefficients_ascending'])),r)
lo,hi=map(S.Rational,data['interval']);assert pol.count_roots(lo,hi)==1
assert Q(str(lo))<box[r].lo<box[r].hi<Q(str(hi))
print('LITERATURE: unique polynomial root in published interval; equality to system radius NOT established by interval overlap')
seed={'variables':[str(x) for x in X],'midpoint':[str(x) for x in mid],'halfwidth':str(eps),'eta':str(eta),'equations':[str(x) for x in F],'centers':[[str(x) for x in z] for z in C],'vertices':[[str(x) for x in z] for z in V],'incidences':inc,'cells':P,'weights':{f'{j},{i}':str(w) for (j,i),w in L.items()}}
(pathlib.Path(__file__).resolve().parents[1]/'data/exact_candidate_seed.json').write_text(json.dumps(seed,indent=2)+'\n')
