"""Outward-rounded binary64 boxes for elementwise operations only."""
import numpy as np
def lo(x):return np.nextafter(x,-np.inf)
def hi(x):return np.nextafter(x,np.inf)
class B:
 __array_priority__=1000
 def __init__(self,a,b=None):
  self.l=np.asarray(a,dtype=np.float64);self.u=np.asarray(b,dtype=np.float64) if b is not None else self.l
  assert np.all(self.l<=self.u) and np.all(np.isfinite(self.l)) and np.all(np.isfinite(self.u))
 @staticmethod
 def v(x):return x if isinstance(x,B)else B(x)
 def __add__(a,b):
  b=B.v(b)
  return B(lo(a.l+b.l),hi(a.u+b.u))
 __radd__=__add__
 def __neg__(a):return B(-a.u,-a.l)
 def __sub__(a,b):return a+(-B.v(b))
 def __rsub__(a,b):return (-a)+b
 def __mul__(a,b):
  b=B.v(b);xy=a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u
  return B(lo(np.minimum.reduce(xy)),hi(np.maximum.reduce(xy)))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=B.v(b);assert np.all(b.l>0)
  return a*B(lo(1/b.u),hi(1/b.l))
 def __rtruediv__(a,b):return B.v(b)/a
 def sq(a):return B(np.where((a.l<=0)&(a.u>=0),0,lo(np.minimum(a.l*a.l,a.u*a.u))),hi(np.maximum(a.l*a.l,a.u*a.u)))
 def root(a):
  assert np.all(a.l>0)
  return B(lo(np.sqrt(a.l)),hi(np.sqrt(a.u)))
 def __getitem__(a,i):return B(a.l[i],a.u[i])

