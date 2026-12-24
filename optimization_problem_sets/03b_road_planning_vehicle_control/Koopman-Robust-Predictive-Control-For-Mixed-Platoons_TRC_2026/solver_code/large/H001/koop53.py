"""P0480-large: full-horizon projections plus a separable global Fenchel bound."""
import numpy as np,time,sys,os,json
from numba import njit
from pathlib import Path

def data(d,a):
 import koopman480 as k
 ks=k.kernels(d,a);T,V=d['periods'],d['platoons']
 assert T<=64 and np.array_equal(a['q'],[2,1]) and a['r_control']==.125
 err=d['projection_error'];M=[];F=[];R=[];base=[]
 for r in ks:
  # Fold every older-generator contribution into a nonnegative causal
  # convolution; R[l] propagates the newly created D-L1 term by l steps.
  m=np.column_stack([r['A'],r['B'],r['H']])
  f=np.vstack([r['D'][:,:5],r['E']@m]);assert f.shape==(80,5)
  w=r['c']+err*r['e'][:,None]
  for i in range(1,T):w[i]+=r['d'][:i]@w[:i][::-1]
  pre=r['fixed']+np.r_[0,r['bd'][:-1].cumsum()]
  b=r['bc'].cumsum(axis=0)+err*(1+r['be'].cumsum())[:,None]
  for i in range(T):b[i]+=pre[:i+1]@w[:i+1][::-1]
  assert np.min(w)>=0 and np.array_equal(r['C'],np.eye(2,3))
  M.append(m);F.append(f);R.append(w);base.append(b)
 x=a['initial256']/256
 init=np.c_[x,np.maximum(0,x[:,0]+x[:,1]/2)/8,a['lead256']/256]
 ref=np.ascontiguousarray(a['reference256'].transpose(1,0,2)/256)
 return (a['profile'],init,ref,np.array(M),np.array(F),np.array(R),np.array(base),err)

@njit
def sweep(u,profile,init,ref,M,F,R,base,err):
 V,T=u.shape;grad=np.empty_like(u)
 wD=np.empty_like(u);wE=np.empty_like(u)
 cost=0.;violate=-1.
 gd=np.empty((T,4));ge=np.empty((T,4))
 sd=np.empty(T);lam=np.empty((T,2))
 for v in range(V):
  k=profile[v];m=M[k];f=F[k];r=R[k];x,y,z,eps=init[v]
  for t in range(T):
   ctrl=u[v,t]
   for j in range(2):
    g0=0.;g1=0.;g2=0.;g3=0.;ss=0.
    for a in range(40*j,40*j+40):
     p=f[a,0]*x+f[a,1]*y+f[a,2]*z+f[a,3]*ctrl+f[a,4]*eps
     s=1. if p>=0 else -1.
     ss+=abs(p);g0+=s*f[a,0];g1+=s*f[a,1];g2+=s*f[a,2];g3+=s*f[a,3]
    if j==0:gd[t,0]=g0;gd[t,1]=g1;gd[t,2]=g2;gd[t,3]=g3;sd[t]=ss
    else:ge[t,0]=g0;ge[t,1]=g1;ge[t,2]=g2;ge[t,3]=g3;se=ss
   xx=m[0,0]*x+m[0,1]*y+m[0,2]*z+m[0,3]*ctrl+m[0,4]*eps
   yy=m[1,0]*x+m[1,1]*y+m[1,2]*z+m[1,3]*ctrl+m[1,4]*eps
   z=m[2,0]*x+m[2,1]*y+m[2,2]*z+m[2,3]*ctrl+m[2,4]*eps
   x=xx;y=yy
   a0=base[k,t,0]+err*se;a1=base[k,t,1]+err*se
   for i in range(t+1):
    a0+=r[i,0]*sd[t-i];a1+=r[i,1]*sd[t-i]
   dx=x-ref[v,t,0];dy=y-ref[v,t,1]
   violate=max(violate,max(abs(dx)+a0-165/256,abs(dy)+a1-160/256))
   rx=dx-max(-a0,min(dx,a0));ry=dy-max(-a1,min(dy,a1))
   lam[t,0]=4*rx;lam[t,1]=2*ry
   cost+=2*rx*rx+ry*ry+.125*ctrl*ctrl
  a0=0.;a1=0.;a2=0.
  for t in range(T-1,-1,-1):
   wd=0.
   for j in range(t,T):
    wd+=r[j-t,0]*abs(lam[j,0])+r[j-t,1]*abs(lam[j,1])
   we=err*(abs(lam[t,0])+abs(lam[t,1]))
   wD[v,t]=wd;wE[v,t]=we
   a0+=lam[t,0];a1+=lam[t,1]
   gx=m[0,0]*a0+m[1,0]*a1+m[2,0]*a2-wd*gd[t,0]-we*ge[t,0]
   gy=m[0,1]*a0+m[1,1]*a1+m[2,1]*a2-wd*gd[t,1]-we*ge[t,1]
   gz=m[0,2]*a0+m[1,2]*a1+m[2,2]*a2-wd*gd[t,2]-we*ge[t,2]
   grad[v,t]=m[0,3]*a0+m[1,3]*a1+m[2,3]*a2-wd*gd[t,3]-we*ge[t,3]+.25*u[v,t]
   a0=gx;a1=gy;a2=gz
 return cost,grad,wD,wE,violate

@njit
def project(x,cap,mu,iters):
 # Projection onto |u_i-u_{i-1}|<=c_i. mu[i] prices increase i-1 -> i.
 V,T=x.shape
 for it in range(iters):
  for parity in range(2):
   for i in range(1+parity,V,2):
    c=cap[i]
    for t in range(T):
     a=x[i,t]-x[i-1,t]+mu[i-1,t]+mu[i+1,t]
     mu[i,t]=.5*(a-max(-c,min(a,c)))
 y=np.empty_like(x)
 for i in range(V):
  for t in range(T):y[i,t]=x[i,t]+mu[i+1,t]-mu[i,t]
 return y

@njit
def clip(u,cap):
 V,T=u.shape
 for i in range(V):
  for t in range(T):
   q=min(1.,max(-1.,u[i,t]))
   if i: q=max(u[i-1,t]-cap[i],min(u[i-1,t]+cap[i],q))
   u[i,t]=q

def optimize(d,a,params,end,steps=27):
 T,V=d['periods'],d['platoons'];cap=a['coupling256']/256
 u=np.zeros((V,T));x=u.copy();mu=np.zeros((V+1,T))
 step=.58
 for it in range(steps):
  cost,g,wD,wE,violate=sweep(x,*params)
  if it%4==0:print('projected',it,cost,violate,np.max(abs(x)),time.time(),flush=True)
  y=project(x-step*g,cap,mu,7 if it<steps-1 else 24)
  x=y+.42*(y-u);u=y
  if time.time()>end-35:break
 clip(u,cap-1.e-10)
 return u,mu/step

def impulse(params):
 profile,init,ref,M,F,R,base,err=params
 T=len(ref[0]);K=len(M)
 H=np.empty((K,T,80))
 for k,(m,f)in enumerate(zip(M,F)):
  H[k,0]=f[:,3]
  v=m[:,3]
  for t in range(1,T):
   H[k,t]=f[:,:3]@v;v=m[:,:3]@v
 return H,np.ascontiguousarray(np.sum(abs(H),axis=1))

@njit
def debit(u,g,wD,wE,H,A,profile,init,M,F,bins,step):
 # The absolute-value identity at anchor a, s=sign(a), is
 # |a+h|-|a|-s*h = 2*(-|a|-s*h)_+.
 # For h=sum b_i*d_i, split |a| in proportion to |b_i|, then use
 # subadditivity of the positive part. Unused lags (before the first
 # time step) receive their own share, and zero perturbation.
 # Each nonnegative hinge multiplier times (signed delta-threshold)_+
 # is majorized by rounding its threshold downward on the given grid.
 V,T=u.shape;L=bins+1
 hist=np.zeros((T,2,L))
 loss=0.;maxloss=0.;simple=0.
 for v in range(V):
  hist[:]=0.
  k=profile[v];m=M[k];f=F[k]
  x,y,z,eps=init[v]
  for t in range(T):
   a=u[v,t]
   for j in range(80):
    val=f[j,0]*x+f[j,1]*y+f[j,2]*z+f[j,3]*a+f[j,4]*eps
    scale=A[k,j]
    if scale<=0:continue
    idx=min(bins,int(abs(val)/(scale*step)))
    w=2*(wD[v,t]if j<40 else wE[v,t])
    if w==0.:continue
    s=-1 if val>=0. else 1
    for lag in range(t+1):
     slope=H[k,lag,j]*s
     hist[t-lag,0 if slope>0 else 1,idx]+=w*abs(slope)
   xx=m[0,0]*x+m[0,1]*y+m[0,2]*z+m[0,3]*a+m[0,4]*eps
   yy=m[1,0]*x+m[1,1]*y+m[1,2]*z+m[1,3]*a+m[1,4]*eps
   z=m[2,0]*x+m[2,1]*y+m[2,2]*z+m[2,3]*a+m[2,4]*eps
   x=xx;y=yy
  for t in range(T):
   best=0.
   simple+=g[v,t]**2/.5
   for side in range(2):
    slope=g[v,t] if side==0 else -g[v,t]
    const=0.
    for j in range(L):
     weight=hist[t,side,j]
     slope-=weight;const+=weight*j*step
     # On the half-line d>=0 the infimum of .125 d^2+slope*d
     # equals -2*min(0,slope)^2. Taking the least over all active
     # hinge prefixes gives the exact separable minimum.
     if slope<0:best=min(best,const-2*slope*slope)
   loss+=best;maxloss=min(maxloss,best)
 return loss,maxloss,simple

def certificate(d,a,params,u,mu,bins=96,step=.002):
 profile,init,ref,M,F,R,base,err=params
 cap=a['coupling256'][1:]/256
 assert mu.shape==(len(u)+1,len(u[0])) and not np.any(mu[[0,-1]])
 value,grad,wD,wE,violate=sweep(u,*params)
 # For any feasible states x in [center-radius,center+radius],
 # q*(x-ref)^2 >= lam*(center-ref)-|lam|*radius-lam^2/(4*q).
 # lam comes from the anchor's exact coordinate projection. The bound
 # touches there whether or not the anchor satisfies the safety box.
 coupled=np.sum(mu[1:-1]*np.diff(u,axis=0)-abs(mu[1:-1])*cap[:,None])
 g=grad+mu[:-1]-mu[1:]
 H,Z=impulse(params)
 loss,worst,simple=debit(u,g,wD,wE,H,Z,profile,init,M,F,bins,step)
 lb=value+coupled+loss
 print('Fenchel',value,'coupled',coupled,'debit',loss,'worst',worst,'first-order',simple,'LB',lb,flush=True)
 return lb

def feasible(d,a,u):
 import koopman480 as model
 ref=a['reference256']/256;lim=a['state_limit256']/256
 cap=a['coupling256']/256-1.e-10
 y=u.copy();margin=1.e-8
 def state(z):
  lo,hi=model.propagation(d,a,z.T)
  violation=np.maximum(hi-ref-lim,ref-lim-lo).max(axis=(0,2))
  return violation,lo,hi
 v,lo,hi=state(y)
 if np.max(v)>-margin:
  base,_,_=state(np.zeros_like(y))
  assert np.max(base)<-1.e-4
  # For each failing vehicle move its whole command towards zero.
  # The safety violation is convex because every radius multiplier
  # is nonnegative. Repair adjacent commands and recheck every box.
  for it in range(8):
   bad=np.flatnonzero(v>-margin)
   if not len(bad):break
   print('safety repair',it,len(bad),float(v.max()),flush=True)
   steps=(-base[bad]-2*margin)/(v[bad]-base[bad])
   if it==7:y*=min(steps)
   else:
    for i,q in zip(bad,steps):
     y[i]*=q
     for sign in (-1,1):
      h=i
      while 0<=h+sign<len(y):
       j=h+sign;c=cap[max(h,j)]
       if np.max(abs(y[j]-y[h]))<=c:break
       y[j]=np.clip(y[j],y[h]-c,y[h]+c);h=j
   v,lo,hi=state(y)
 assert v.max()<=-1.e-9
 states=np.clip(ref,lo+1.e-10,hi-1.e-10)
 sol=dict(controls=np.ascontiguousarray(y.T),states=states)
 report=model.verify(d,a,sol)
 assert report['passed'] and report['maximum_reachability_violation']<=1.e-10
 print('full native replay',report,flush=True)
 return sol,report['objective']

def solve(n,d,a,out,deadline):
 assert n=='P0480-large' and d['array_sha256']=='d27e0a89218a5858673da754a5459136032d43cf4fc177cf719e693b7072d8c0'
 assert np.array_equal(a['state_limit256'],[165,160])
 params=data(d,a)
 u,mu=optimize(d,a,params,deadline,22)
 sol,val=feasible(d,a,u)
 low=certificate(d,a,params,u,mu,512,.0005)
 # Downward numerical cushion; this is not a rational proof of equality.
 low=float(np.floor((low-.1)*100)/100)
 assert np.isfinite(low) and low<=val
 np.savez_compressed(Path(out)/'anchor53.npz',anchor=u,dual=mu)
 print('bracket',low,val,(val-low)/val,flush=True)
 return dict(bound=low,solution=sol,method='Causal radius convolution; Fenchel support with separable absolute-value hinge envelopes; full native robust reach replay')




