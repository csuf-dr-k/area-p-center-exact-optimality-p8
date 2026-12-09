"""High-precision reconstruction of the Melissen-Schuur 8-circle candidate (discovery only).
Symmetric family: centers (a,b),(1-a,b),(a,1-b),(1-a,1-b),(c,1/2),(1-c,1/2),(1/2,d),(1/2,1-d).
Tight contacts (all four types) h1..h4 = 0 and stationarity det(dh/d(a,b,c,d)) = 0.
"""
import mpmath as mp, json
mp.mp.dps = 80
h = lambda a,b,c,d,R: [a*a+b*b-R*R,
                       c*c+(2*b-mp.mpf(1)/2)**2-R*R,
                       (2*a-mp.mpf(1)/2)**2+d*d-R*R,
                       (c+R-mp.mpf(1)/2)**2+(mp.mpf(1)/2-d)**2-R*R]
def J(a,b,c,d,R):
    half=mp.mpf(1)/2
    return mp.matrix([[2*a,2*b,0,0,-2*R],
                      [0,4*(2*b-half),2*c,0,-2*R],
                      [4*(2*a-half),0,0,2*d,-2*R],
                      [0,0,2*(c+R-half),-2*(half-d),2*(c+R-half)-2*R]])
def eqs(a,b,c,d,R):
    M = J(a,b,c,d,R)
    A = mp.matrix(4,4)
    for i in range(4):
        for j in range(4): A[i,j]=M[i,j]
    return h(a,b,c,d,R)+[mp.det(A)]
x0 = [0.20860343034638332, 0.15569436635788533, 0.17939330281386331, 0.24678218828376594, 0.26030010588652563]
sol = mp.findroot(eqs, x0)
a,b,c,d,R = sol
print('R =', mp.nstr(R, 60))
for n,v in zip('abcd',(a,b,c,d)): print(n,'=',mp.nstr(v,40))
coef=[16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,-684913065984,309841625088]
P = lambda r: sum(cf*r**k for k,cf in enumerate(coef))
print('P28(R) =', mp.nstr(P(R),5), '  residuals', [mp.nstr(e,3) for e in eqs(*sol)])
# KKT multipliers: grad R + sum mu_k grad h_k = 0
M = J(a,b,c,d,R)
A = mp.matrix(5,4)
for i in range(4):
    for j in range(5): A[j,i]=M[i,j]
rhs = mp.matrix([0,0,0,0,-1])
mu = mp.lu_solve(A[0:4,0:4], rhs[0:4]) if False else None
# solve least squares exactly: 5 eqs 4 unknowns (consistent at optimum)
mu = mp.qr_solve(A, rhs)[0]
print('mu =', [mp.nstr(m,15) for m in mu], ' residual', mp.nstr(mp.norm(A*mu-rhs),5))
json.dump({k:mp.nstr(v,70) for k,v in zip('abcdR',(a,b,c,d,R))} | {'mu':[mp.nstr(m,40) for m in mu]}, open('optimum_hp.json','w'), indent=1)
