from common import *
from numba import njit
import resource60 as mod
pid='P0060'
d,a=load(pid)
ids=a['ids'];u=a['cost'];b=a['benefit'];beta=1.
N=len(u);M=len(ids)
C=np.zeros((M,4,6));Z=np.zeros((M,4))
for k,(w,p,z) in enumerate(mod.coefficients(a)):
 C[:,k,:5]=w;C[:,k,5]=-p;Z[:,k]=z
@njit
def run(lim,C,Z,ids,u,b,x,x0,Y,q,tau,sigma,R,B,theta):
 n=len(u);m=len(ids);gx=np.empty(n+1);row=np.zeros(4)
 for r in range(lim):
  gx[:n]=-b;gx[n]=theta
  primal=-np.dot(b,x[:n])+theta*x[n];dual=0.
  for i in range(m):
   score=-1e20;ss=0.
   for k in range(4):
    v=Z[i,k]+C[i,k,5]*x0[n]
    for h in range(5):v+=C[i,k,h]*x0[ids[i,h]]
    score=max(score,v)
    row[k]=Y[i,k]+sigma[i]*v;ss+=row[k]
   primal+=score
   base=(ss-1.)*.25
   for j in range(4):
    hi=0.;cnt=0
    for k in range(4):
     if row[k]>base:hi+=row[k];cnt+=1
    base=(hi-1)/cnt
   for k in range(4):
    y=max(0.,row[k]-base)
    Y[i,k]=y;dual+=y*Z[i,k];gx[n]+=y*C[i,k,5]
    for h in range(5):gx[ids[i,h]]+=y*C[i,k,h]
  q+=(np.dot(x0[:n],u)-B)*R
  mm=1.e30
  for j in range(n):
   mm=min(mm,gx[j]/u[j]);gx[j]+=q*u[j]
  dual+=B*mm
  for j in range(n+1):
   z=max(0.,x[j]-tau[j]*gx[j]);x0[j]=2*z-x[j];x[j]=z
 return q,primal,dual,gx[n],mm
if __name__=='__main__':
 q=1.;x=np.r_[np.full(N,d['budget']/u.sum()),2.];x0=x.copy();Y=np.full((M,4),.25)
 tau=.98/np.r_[np.bincount(ids.ravel(),weights=abs(C[:,:,:5]).sum(1).ravel())+u,abs(C[:,:,5]).sum()]
 sigma=.98/abs(C).sum(axis=2).max(axis=1)
 R=.98/u.sum()
 for r in (1,9,30,60,100,200,300,300):
  start=time.time();q,primal,dual,g,mm=run(r,C,Z,ids,u,b,x,x0,Y,q,tau,sigma,R,d['budget'],d['theta'])
  print(r,time.time()-start,q,primal,dual,g,mm,x[-1],flush=True)
  np.savez(OUT/'p60.npz',x=x,Y=Y)
