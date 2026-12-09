# Exploration (own code, untrusted): shape polynomials mod P28 by modular Euclid + CRT + rational reconstruction.
import pickle, time, sys, sympy as sp
from fractions import Fraction
from math import gcd
a,b,c,d,r = sp.symbols('a b c d r')
H = sp.Rational(1,2)
co = [16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,
      1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,
      25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,
      -684913065984,309841625088]
N = 28
f1 = a**2+b**2-r**2; f2 = c**2+(H-2*b)**2-r**2; f3 = d**2+(H-2*a)**2-r**2
f4 = (H-c)**2+(H-d-r)**2-r**2; g0 = a*d*(H-2*b)*(H-c) - b*c*(H-2*a)*(H-d-r)
Lc, mK = sp.Poly(g0, d).all_coeffs(); Lc = sp.expand(Lc); Kc = sp.expand(-mK)
E3 = sp.expand(Lc**2*f3 - (Lc*d+Kc)*g0)
E4 = sp.expand(sp.cancel(sp.together(f4.subs(d, Kc/Lc)*Lc**2)))
gam = r**2-(H-2*b)**2; alp = r**2-b**2
def redq(e, v, s):
    p = sp.Poly(e, v); x0 = 0; x1 = 0
    for (k,), cf in p.terms():
        q, t = divmod(k, 2)
        if t == 0: x0 += cf*s**q
        else: x1 += cf*s**q
    return sp.expand(x0), sp.expand(x1)
e30,e31 = redq(E3,c,gam); e40,e41 = redq(E4,c,gam)
R1 = sp.expand(e30*e41-e40*e31); R2 = sp.expand(e30**2-gam*e31**2)
r10,r11 = redq(R1,a,alp); r20,r21 = redq(R2,a,alp)
S1 = sp.expand(r10*r21-r20*r11); S2 = sp.expand(r10**2-alp*r11**2)
pickle.dump(dict(Lc=Lc,Kc=Kc,E3=E3,E4=E4,e30=e30,e31=e31,e40=e40,e41=e41,R1=R1,R2=R2,r10=r10,r11=r11,r20=r20,r21=r21,S1=S1,S2=S2),open('chain.pkl','wb'))
# ---- modular arithmetic in GF(p)[r]/(M)
def tomodpoly(expr, vars_, p):
    P = sp.Poly(expr, *vars_)
    out = {}
    for mon, cf in P.terms():
        cf = sp.Rational(cf)
        out[mon] = (int(cf.p) * pow(int(cf.q), -1, p)) % p
    return out
class F:
    def __init__(s, p):
        s.p = p
        lc = co[-1] % p
        il = pow(lc, -1, p)
        s.M = [(x*il) % p for x in co]   # monic, low->high
    def red(s, x):
        p = s.p; x = x[:]
        for i in range(len(x)-1, N-1, -1):
            t = x[i]
            if t:
                for j in range(N):
                    x[i-N+j] = (x[i-N+j] - t*s.M[j]) % p
        x = x[:N]
        return x + [0]*(N-len(x))
    def mul(s, x, y):
        p = s.p; z = [0]*(2*N-1)
        for i, xi in enumerate(x):
            if xi:
                for j, yj in enumerate(y):
                    z[i+j] += xi*yj
        return s.red([v % p for v in z])
    def add(s, x, y): return [(u+v) % s.p for u, v in zip(x, y)]
    def sub(s, x, y): return [(u-v) % s.p for u, v in zip(x, y)]
    def const(s, k): return [k % s.p] + [0]*(N-1)
    def iszero(s, x): return not any(x)
    def inv(s, x):
        p = s.p
        def trim(u):
            u = u[:]
            while u and u[-1] == 0: u.pop()
            return u
        def pdivmod(u, v):
            u = u[:]; q = [0]*max(1, len(u)-len(v)+1); iv = pow(v[-1], -1, p)
            while len(u) >= len(v) and u:
                k = len(u)-len(v); t = (u[-1]*iv) % p; q[k] = t
                for j in range(len(v)): u[k+j] = (u[k+j]-t*v[j]) % p
                u = trim(u)
            return trim(q), u
        def pmul(u, v):
            if not u or not v: return []
            z = [0]*(len(u)+len(v)-1)
            for i, ui in enumerate(u):
                for j, vj in enumerate(v): z[i+j] = (z[i+j]+ui*vj) % p
            return trim(z)
        def psub(u, v):
            n = max(len(u), len(v)); z = [((u[i] if i < len(u) else 0)-(v[i] if i < len(v) else 0)) % p for i in range(n)]
            return trim(z)
        r0, r1 = trim(s.M), trim(x); t0, t1 = [], [1]
        while r1:
            q, rr = pdivmod(r0, r1)
            r0, r1 = r1, rr
            t0, t1 = t1, psub(t0, pmul(q, t1))
        if len(r0) != 1: raise ZeroDivisionError
        ic = pow(r0[0], -1, p)
        res = [(v*ic) % p for v in t0]
        return (res + [0]*N)[:N]
    def pw(s, x, k):
        out = s.const(1)
        for _ in range(k): out = s.mul(out, x)
        return out
    def evalpoly(s, dct, assign):
        # dct: monomial exps over vars; assign: list of field elements per var
        tot = s.const(0)
        cache = {}
        for mon, cf in dct.items():
            term = s.const(cf)
            for vi, e in enumerate(mon):
                if e:
                    key = (vi, e)
                    if key not in cache: cache[key] = s.pw(assign[vi], e)
                    term = s.mul(term, cache[key])
            tot = s.add(tot, term)
        return tot
rvar = None
def solve_mod(p):
    Fp = F(p)
    R = [0, 1] + [0]*(N-2)
    def bpoly(expr):
        P = sp.Poly(expr, b)
        deg = P.degree()
        out = []
        for k in range(deg, -1, -1):
            cf = P.coeff_monomial(b**k)
            dct = tomodpoly(cf, [r], p) if cf != 0 else {}
            out.append(Fp.evalpoly(dct, [R]) if dct else Fp.const(0))
        return out
    A, B = bpoly(S1), bpoly(S2)
    def strip(u):
        while u and Fp.iszero(u[0]): u = u[1:]
        return u
    while B:
        ib = Fp.inv(B[0])
        A = A[:]
        while len(A) >= len(B) and A:
            q = Fp.mul(A[0], ib)
            for i in range(len(B)): A[i] = Fp.sub(A[i], Fp.mul(q, B[i]))
            A = strip(A)
        A, B = B, A
    if len(A) != 2: return None
    beta = Fp.mul(Fp.sub(Fp.const(0), A[1]), Fp.inv(A[0]))
    def ev(expr, vars_, vals):
        return Fp.evalpoly(tomodpoly(expr, vars_, p), vals)
    al = Fp.mul(Fp.sub(Fp.const(0), ev(r10, [b, r], [beta, R])), Fp.inv(ev(r11, [b, r], [beta, R])))
    ga = Fp.mul(Fp.sub(Fp.const(0), ev(e30, [a, b, r], [al, beta, R])), Fp.inv(ev(e31, [a, b, r], [al, beta, R])))
    de = Fp.mul(ev(Kc, [a, b, c, r], [al, beta, ga, R]), Fp.inv(ev(Lc, [a, b, c, r], [al, beta, ga, R])))
    return [al, beta, ga, de]
def ratrec(u, m):
    # rational reconstruction: find n/d with |n|,d <= sqrt(m/2)
    bound = int((m//2) ** 0.5) if m < 2**1000 else None
    import math
    bound = math.isqrt(m//2)
    r0, r1, s0, s1 = m, u % m, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q*r1
        s0, s1 = s1, s0 - q*s1
    if s1 == 0 or abs(s1) > bound: return None
    return Fraction(r1, s1) if s1 > 0 else Fraction(-r1, -s1)
t = time.time()
p = 2**62
mods = []; prev = None; modulus = 1; crt = None
while True:
    p = int(sp.prevprime(p))
    try:
        res = solve_mod(p)
    except ZeroDivisionError:
        print('skip', p); continue
    if res is None: print('bad deg', p); continue
    if crt is None:
        crt = [[v for v in comp] for comp in res]; modulus = p
    else:
        inv_m = pow(modulus, -1, p)
        for ci in range(4):
            for k in range(N):
                x = crt[ci][k]; y = res[ci][k]
                crt[ci][k] = x + modulus * (((y - x) * inv_m) % p)
        modulus *= p
    rec = []
    ok = True
    for ci in range(4):
        row = []
        for k in range(N):
            q = ratrec(crt[ci][k] % modulus, modulus)
            if q is None: ok = False; break
            row.append(q)
        if not ok: break
        rec.append(row)
    nprimes = len(str(modulus))
    if ok and rec == prev:
        print('stable after modulus digits', nprimes, round(time.time()-t, 1)); break
    prev = rec if ok else None
    if nprimes % 200 < 19: print('modulus digits', nprimes, round(time.time()-t, 1), flush=True)
    if nprimes > 6000: print('giving up'); sys.exit(1)
pickle.dump(rec, open('shape_rec.pkl', 'wb'))
for name, row in zip('abcd', rec):
    nd = max(len(str(abs(q.numerator))) for q in row); dd = max(len(str(q.denominator)) for q in row)
    import mpmath as mp
    mp.mp.dps = 60
    mag = max(abs(mp.mpf(q.numerator)/q.denominator) for q in row)
    print(name, 'num digits', nd, 'den digits', dd, 'max |coef|', mp.nstr(mag, 5))
