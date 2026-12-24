import numpy as np
lo=lambda x:np.nextafter(x,-np.inf)
hi=lambda x:np.nextafter(x,np.inf)
class IV:
 __array_priority__=900
 def __init__(self,l,u=None):
  self.l=np.asarray(l,dtype=float); self.u=self.l if u is None else np.asarray(u,dtype=float)
  assert (self.l<=self.u).all()
 def __getitem__(self,k):return IV(self.l[k],self.u[k])
 def __neg__(self):return IV(-self.u,-self.l)
 def __add__(self,x):
  x=iv(x);return IV(lo(self.l+x.l),hi(self.u+x.u))
 __radd__=__add__
 def __sub__(self,x):return self+(-iv(x))
 def __rsub__(self,x):return -self+x
 def __mul__(self,x):
  x=iv(x)
  if self.l.min()>=0 and x.l.min()>=0:return IV(lo(self.l*x.l),hi(self.u*x.u))
  a=self.l*x.l;b=self.l*x.u;c=self.u*x.l;d=self.u*x.u
  return IV(lo(np.minimum(np.minimum(a,b),np.minimum(c,d))),hi(np.maximum(np.maximum(a,b),np.maximum(c,d))))
 __rmul__=__mul__
 def __truediv__(self,x):
  x=iv(x);assert x.l.min()>0
  return self*IV(lo(1./x.u),hi(1./x.l))
 def __rtruediv__(self,x):return iv(x)/self
 def sqrt(self):return IV(lo(np.sqrt(self.l)),hi(np.sqrt(self.u)))
 def max(self,x):return IV(np.maximum(self.l,iv(x).l),np.maximum(self.u,iv(x).u))
 def min(self,x):return IV(np.minimum(self.l,iv(x).l),np.minimum(self.u,iv(x).u))
 def mid(self):return .5*(self.l+self.u)
 def err(self,v):return hi(np.maximum(hi(v-self.l),hi(self.u-v)))
 def mag(self):return np.maximum(-self.l,self.u)
def iv(x):return x if isinstance(x,IV)else IV(x)
def agg(a,g,k,precision=1e-12):
 assert len(g)<400000 and np.max(np.bincount(g))<4000
 t=iv(a)
 l=np.bincount(g,weights=t.l,minlength=k);u=np.bincount(g,weights=t.u,minlength=k)
 e=np.bincount(g,weights=t.mag(),minlength=k)*precision
 return IV(lo(l-e),hi(u+e))
def cat(*items):return IV(np.concatenate([np.atleast_1d(i.l)for i in items]),np.concatenate([np.atleast_1d(i.u)for i in items]))
def isum(a):
 import math
 v=iv(a)
 return IV(lo(lo(math.fsum(v.l))),hi(hi(math.fsum(v.u))))
def check_box(x,active,eps,slack,T,H):
 # preconditioned gradient map w -> w - M g(w)
 n=len(T.l);assert n<2000
 A=(H.l+H.u)*.5;R=H.err(A)
 M=np.linalg.inv(A)
 err=abs(np.eye(n)-M@A)+abs(M)@R+3e-12*(1+abs(M)@H.mag())
 r=np.max(err.sum(1))*1.000001
 delta=(abs(M)@T.mag()).max()*1.000001
 print('certificate',r,delta,eps,slack.min(),x[active].min(),flush=True)
 assert delta+r*eps<eps*.99999 and r<1 and slack.min()>0 and x[active].min()>eps
 assert (x[~active]==0).all()
 return dict(inverse_error=float(r),fixed_point_shift=float(delta),min_slack=float(slack.min()),min_multiplier=float(x[active].min()),radius=eps,dimension=int(n))
