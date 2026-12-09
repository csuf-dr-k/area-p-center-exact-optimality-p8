# Own code (untrusted): choose the root interval and emulate the PE.iv checks exactly.
import pickle
from fractions import Fraction as Fr
import mpmath as mp
co = [16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,
      1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,
      25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,
      -684913065984,309841625088]
P = lambda x: sum(c*x**k for k,c in enumerate(co))
mp.mp.dps = 200
rho = mp.findroot(P, mp.mpf('0.2603001058865249'))
n = int(mp.floor(rho*mp.mpf(10)**60))
lo, hi = Fr(n,10**60), Fr(n+1,10**60)
print('sign P(lo), P(hi):', P(lo) > 0, P(hi) > 0)
bd = pickle.load(open('bridge_data.pkl','rb'))
Dn, ints = bd['Dn'], bd['ints']
mQ = [Fr(3892359894466132844129150406717775580146988581922347833599569455269667095384589, 25000000000000000000000000000000000000000000000000000000000000000000000000000000),
      Fr(162971446989867964271922551722102522767689576589445566220062748177855245921283, 781250000000000000000000000000000000000000000000000000000000000000000000000000),
      Fr(493564376461524971911472484567175483105400739471422484742548921430751541740811, 2000000000000000000000000000000000000000000000000000000000000000000000000000000),
      Fr(17939330303642032658504922529494120043602253734054616846745483265132641181396511, 100000000000000000000000000000000000000000000000000000000000000000000000000000000),
      Fr(26030010588652494367050864655163060377584407105988691790762263654205796133745859, 100000000000000000000000000000000000000000000000000000000000000000000000000000000)]
eps = Fr(1,10**40)
assert mQ[4]-eps <= lo and hi <= mQ[4]+eps
def imul(p,q):
    pr = [p[0]*q[0],p[0]*q[1],p[1]*q[0],p[1]*q[1]]; return (min(pr),max(pr))
def horner_iv(cs, I):
    h = (Fr(cs[-1]),Fr(cs[-1]))
    for c in reversed(cs[:-1]):
        m = imul(h, I); h = (m[0]+c, m[1]+c)
    return h
I = (lo,hi)
worst = None
for i,cs in enumerate(ints):
    v = horner_iv(cs, I)
    Klo = Dn*(mQ[i]-eps); Khi = Dn*(mQ[i]+eps)
    ok = v[0]-Klo > 0 and Khi - v[1] > 0
    marg = min(v[0]-Klo, Khi-v[1])/(Dn*eps)
    print('coord',i,'ok',ok,'relative margin', float(marg), 'interval width/D', float((v[1]-v[0])/Dn))
# literature interval and divided difference
L0, H0 = Fr(6507502647,25000000000), Fr(2603001059,10000000000)
J = (L0,H0)
nn = len(co)-1
def b_iv(k):  # b_k(r) = sum_{j>=k} c_j r^{j-k}, Horner in r
    return horner_iv(co[k:], J)
q = b_iv(nn)
for k in range(nn-2, -1, -1):
    m = imul(q, J); bk = b_iv(k+1); q = (m[0]+bk[0], m[1]+bk[1])
print('DQ interval on literature box', float(q[0]), float(q[1]))
print('P28 derivative at rho ~', mp.nstr(mp.diff(P, rho), 10))
pickle.dump(dict(lo=lo,hi=hi,n=n), open('root_iv.pkl','wb'))
