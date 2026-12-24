from frozen101 import *
import competition475 as m
from numba import njit
pid='P0475';d,a=load(pid)
market=m.Market(a)
e=market.e;D=market.d;b=market.b;I=market.neighbors;den=m.DEN
c=market.cost/m.PRICE
@njit
def probe(y,e,D,b,I):
 x=np.zeros(len(b));h=x.copy()
 for j in range(20):
  for i in range(len(b)):
   r=b[i]-y*1024;t=1024.
   for k in range(4):
    r-=e[k,i]*x[I[k,i]];t-=e[k,i]*h[I[k,i]]
   x[i]=max(0,r)/D[i];h[i]=t/D[i] if r>0 else 0.
 return x,h
if __name__=='__main__':
 y=3.3
 for i in range(15):
  x,h=probe(y,e,D,b,I);F0=x.sum()/h.sum()-np.maximum(0,y-c).sum()
  print(y,x.sum(),h.sum(),F0,flush=True)
  y+=F0/(1+(y>c).sum())
  if abs(F0)<1e-10:break
 np.save('market475.npy',np.array([y]))
 resid=(b-y*den-sum(e[k]*x[I[k]]for k in range(4)))/den
 print('mins',np.min(abs(resid)))
 for side in [-1,1]:
  ii=np.where(side*resid>0)[0];order=ii[np.argsort(abs(resid[ii]))]
  z=abs(resid[order]);w=den/D[order];W=w.cumsum();L=(z*w).cumsum()
  for delta in [1.e-5,.0001,.001,.01,.1,.3,.5,1,2,3,4,5,6,7,8,9]:
   k=np.searchsorted(z,delta)-1
   if k<0:continue
   print(side,delta,round((y+side*delta-c.min())*(delta*W[k]-L[k])/h.sum()/delta**2,5))
