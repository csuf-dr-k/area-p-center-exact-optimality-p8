from fractions import Fraction as Q
from dataclasses import dataclass
import sympy as S

@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __add__(self,o):
        o=iv(o); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,o): return self+-iv(o)
    def __rsub__(self,o): return iv(o)+-self
    def __mul__(self,o):
        o=iv(o); p=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]; return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=iv(o); assert o.lo*o.hi>0, 'interval division by possible zero'; return self*I(1/o.hi,1/o.lo)
    def __pow__(self,n):
        if n<0:return iv(1)/self**(-n)
        if n==0:return iv(1)
        if n%2:return self*self**(n-1)
        h=self**(n//2); return I(Q(0) if h.lo<=0<=h.hi else min(h.lo*h.lo,h.hi*h.hi),max(h.lo*h.lo,h.hi*h.hi))
    def absmax(self):return max(abs(self.lo),abs(self.hi))
def iv(x):
    if isinstance(x,I):return x
    x=Q(str(x));return I(x,x)
