import numpy as np
import time, json, hashlib
from fractions import Fraction as F

def run(pid,d,a,out,seed,seconds):
 rng=np.random.default_rng(seed);begin=time.monotonic();end=begin+seconds
 def dump(i,best,**extra):
  p=out/'progress.json';tmp=out/'progress.pending'
  tmp.write_text(json.dumps(dict(problem=pid,upper=best,iterations=i,**extra),allow_nan=False));tmp.replace(p)
 def save(sol):
  tmp=out/'candidate.tmp'
  with tmp.open('wb')as f:np.savez_compressed(f,**sol)
  tmp.replace(out/'solution.npz')
 assert pid=='P0532'
 import transport532 as m
 x,y=a['left'],a['right'];nx=int(sum(x));ny=int(sum(y));mass=nx*ny
 ex=np.r_[0,x.cumsum()*ny];ey=np.r_[0,y.cumsum()*nx];scale=d['objective_scale']
 X=(ex[1:]+ex[:-1]);Y=(ey[1:]+ey[:-1]);z,inv=m.levels(a)
 # Affine part until t and constant thereafter. Use a slightly larger rational t and
 # decrease the plateau to w(t) to obtain a lower integral.
 t=F(292893218813453,10**15)
 assert (1-t)**2<F(1,2)
 lower=F(2)-4*t
 for edges,mid in ((ex,X),(ey,Y)):
  for left,right,q in zip(edges,edges[1:],mid):
   l=F(int(left),mass);r=min(t,F(int(right),mass))
   if l>=r:break
   lower+=F(int(q),2*mass)*2*((t-l)**2-(t-r)**2)
 lower*=scale
 def init(c):
  points=np.unique(np.r_[ex,ey[ey<c],c,mass+c-ey[ey>c]])
  u=points[:-1];v=np.where(u<c,u,mass+c-1-u)
  i=np.searchsorted(ex,u,side='right')-1;j=np.searchsorted(ey,v,side='right')-1
  return i,j,np.diff(points)
 def exact(T):
  i,j=np.nonzero(T);ticks=X[i]+Y[j];q=T[i,j];s=np.argsort(ticks)
  prev=raw=0;tail=mass
  for u in s:
   a0=int(ticks[u]);val=2*tail*(mass-tail)
   if 2*tail>mass:val=mass*mass-val
   raw+=(a0-prev)*val;tail-=int(q[u]);prev=a0
  assert tail==0
  return F(scale*raw,2*mass**3)
 best=None;trial=0;last=-50;bestplan=None
 while trial==0 or time.monotonic()<end:
  if trial<100 or trial%16==0:
   cut=int(t*mass)+int(rng.integers(-mass//1000,mass//1000)) if trial else 2928076239
   i,j,q=init(cut);T=np.zeros((len(x),len(y)),dtype='i8');np.add.at(T,(i,j),q)
  else:
   T=bestplan.copy();i,j=np.nonzero(T);indices=np.arange(len(i))
   for _ in range(15):
    s=int(rng.choice(indices));k=s+int(rng.integers(-8,9))
    if k<0 or k>=len(i)or i[k]==i[s]or j[k]==j[s]:continue
    u,v,w,h=i[k],j[k],i[s],j[s]
    lim=min(int(T[u,v]),int(T[w,h]))
    if lim<=0:continue
    take=lim if rng.random()<.6 else int(rng.integers(1,lim+1))
    T[u,v]-=take;T[w,h]-=take;T[u,h]+=take;T[w,v]+=take
    value=exact(T)
    if value>=best:
     T[u,v]+=take;T[w,h]+=take;T[u,h]-=take;T[w,v]-=take
  trial+=1;cur=exact(T)
  if best is None or cur<best:
   assert np.all(T.sum(1)==x*ny)and np.all(T.sum(0)==y*nx)and T.min()>=0 and lower<=cur
   s0=d['mass_scale'];tmp=np.zeros(len(z),dtype='i8');np.add.at(tmp,inv,T.ravel())
   tail=tmp[::-1].cumsum()[::-1][1:]*s0/mass
   sol=dict(plan=T*s0/mass,tail=tail,excess=np.maximum(0,tail-s0/2))
   res=m.verify(d,a,sol);assert res['passed'] and abs(cur-res['objective'])<.001
   save(sol);best=cur;bestplan=T.copy();last=-50
  if time.monotonic()-last>20:
   dump(trial,float(np.nextafter(float(best),np.inf)),exact_upper=str(best),lower=float(np.nextafter(float(lower),-np.inf)),exact_lower=str(lower),verified=True);last=time.monotonic()
 dump(trial,float(np.nextafter(float(best),np.inf)),exact_upper=str(best),lower=float(np.nextafter(float(lower),-np.inf)),exact_lower=str(lower),verified=True)
