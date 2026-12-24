from pathlib import Path as P
import os,sys,time,hashlib,json
for var in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS','MKL_NUM_THREADS']:os.environ[var]='1'
from numba import njit
import numpy as np
from scipy.optimize import linprog,minimize
b=P(__file__).resolve().parent
r=b.parents[1]
sd=r/'inputs31/P0202-large'
d=json.loads((sd/'instance.json').read_bytes())
a=dict(np.load(sd/'data.npz',allow_pickle=False))
T,N,W=74,132,128
cap=np.minimum(a['cap'],22).astype(np.float64)
pricecap=np.stack((cap,cap//2),axis=1)
work=a['upper']+a['lower']
yard_L=a['load']
cost=1.35*np.arange(3)+np.einsum('w,wik->ik',a['prob'],(.32*yard_L+.28*a['unload'])[:,:,None]+.484*np.maximum(yard_L[:,:,None]-10*np.arange(3),0))
weight=np.maximum(20-yard_L,0)
free=3300-yard_L.sum(1)
def yard():
 u=linprog(cost[:,2]-cost[:,1],A_ub=weight,b_ub=free,bounds=(0,1),options={'threads':1})
 assert u.success
 g=-u.ineqlin.marginals
 print('yard',u.fun+cost[:,1].sum(),np.min(cost[:,1:]+np.stack((0*g@weight,g@weight),axis=1),axis=1).sum()-g@free)
 return g,u.x
@njit(cache=True)
def dispatch(X,h,m,plan,be,ae,af,bf,rel,delay,prob,cap):
 # time index is 0 based. Slot f is the last occupied time.
 B=len(prob)
 n=len(plan)
 H=len(cap)
 G=np.zeros_like(X)
 total=0.
 for w in range(B+1):
  wt=1. if w==0 else prob[w-1]
  for t in range(H):
   for k in range(2):
    G[w,t,k]=-wt*cap[t,k]
    total+=X[w,t,k]*G[w,t,k]
 A=np.empty((B+1,H))
 choose=np.empty((B+1,H),np.int32)
 bestEnd=np.empty((B+1,H),np.int32)
 goals=np.zeros(n)
 for i in range(n):
  for w in range(B+1):
   date=af[i] if w==0 else rel[w-1,i]
   for f in range(H):
    base=1.e8
    mode=-1
    for k in range(2):
     start=f+1-h[i,k]
     if start<date or (w==0 and f>bf[i]):continue
     value=0.
     for dt in range(h[i,k]):
      u=m[i,k,dt]
      value+=X[w,start+dt,0]*u+X[w,start+dt,1]*(u//2)
     if w==0:value+=plan[i]*(max(0,ae[i]-start)+max(0,f-be[i]))
     if value<base:
      base=value;mode=k
    A[w,f]=base
    choose[w,f]=mode
   if w==0:continue
   best=1.e9;idx=-1
   for f in range(H):
    if A[w,f]<best:
     best=A[w,f];idx=f
    bestEnd[w,f]=idx
   best=1.e9;idx=-1
   for f in range(H-1,-1,-1):
    best+=delay[i]
    if A[w,f]<best:
     best=A[w,f];idx=f
    e=bestEnd[w,f]
    if best<A[w,e]:
     bestEnd[w,f]=idx
     A[0,f]+=prob[w-1]*best
    else:A[0,f]+=prob[w-1]*A[w,e]
  fst=np.argmin(A[0])
  total+=A[0,fst]
  goals[i]=fst
  for w in range(B+1):
   wt=1. if w==0 else prob[w-1]
   f=fst if w==0 else bestEnd[w,fst]
   k=choose[w,f]
   start=f+1-h[i,k]
   for dt in range(h[i,k]):
    u=m[i,k,dt]
    G[w,start+dt,0]+=wt*u
    G[w,start+dt,1]+=wt*(u//2)
 return total,G,goals
def solve(steps=2400):
 t=time.perf_counter()
 gamma,yardmix=yard()
 rr=(np.arange(9)[:,None]+a['af'][None,:])
 probrel=np.stack([(a['prob'][:,None]*(a['release']==ri[None,:])).sum(0)for ri in rr])
 args=(a['h'],work,a['plan'],a['be']-1,a['ae']-1,a['af']-1,a['bf']-1)
 best=-1.
 def report(X,z,e,mode):
  nonlocal best
  if z>best:
   best=z
   tmp=b/'priced.work.npz'
   np.savez(tmp,X=X,gamma=gamma,ends=e,dual=z)
   tmp.replace(b/'priced.npz')
  if calls%100==1:print('dual',mode,calls,z,best,round(time.perf_counter()-t,2),flush=True)
 def fun(x):
  nonlocal calls
  calls+=1
  X=np.ascontiguousarray(x.reshape(-1,T,2)/np.sqrt(mass[:,None,None]))
  z,g,e=dispatch(X,*args,rel,a['delay'],prob,pricecap)
  report(X,z,e,mode)
  if time.perf_counter()-t>3500:raise TimeoutError
  return -z,(-g/np.sqrt(mass[:,None,None])).ravel()
 def common(x):
  nonlocal calls
  calls+=1
  X=np.repeat(x.reshape(2,T,2),[1,W],axis=0)
  z,g,e=dispatch(X,*args,rel,a['delay'],prob,pricecap)
  report(X,z,e,mode)
  return -z,-np.stack((g[0],g[1:].sum(0))).ravel()
 rel=a['release']-1;prob=a['prob']
 mass=np.r_[1.,prob]
 mode='common';calls=0
 # price initial plan and recourse separately, start with a low slope
 x=np.maximum(0,34-np.arange(T))*.13
 X=np.zeros((2,T,2));X[0,:,0]=x*.35;X[1,:,0]=x
 for step in [350,650]:
  res=minimize(common,X.ravel(),jac=True,bounds=[(0,35)]*X.size,method='L-BFGS-B',options={'maxiter':step,'maxcor':18,'ftol':1e-12,'maxls':65})
  X=res.x.reshape(2,T,2)
  print('common',res.message,best,flush=True)
 X=np.load(b/'priced.npz')['X'];mode='individual';calls=0
 # scale probabilities out of the variable metric
 res=minimize(fun,(X*np.sqrt(mass[:,None,None])).ravel(),jac=True,bounds=[(0,None)]*X.size,method='L-BFGS-B',options={'maxiter':steps,'maxcor':18,'ftol':1e-11,'maxls':80})
 print('final',res.message,best)
if __name__=='__main__':solve()
