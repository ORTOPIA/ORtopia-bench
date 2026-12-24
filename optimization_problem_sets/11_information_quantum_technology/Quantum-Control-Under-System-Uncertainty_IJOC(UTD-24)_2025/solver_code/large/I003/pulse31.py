"""Segmented Euler powers, exact CVaR epigraph, full time-grid replay."""
import os,sys,time,json,itertools,hashlib
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from scipy.optimize import minimize
from scipy.optimize import Bounds,LinearConstraint
def setup(d):
 global pt,steps,tq,W,n,pen
 import pulse_train as pt
 _,steps,_,tq,p=pt.pulse_inputs(d)
 W=[]
 for perm in itertools.permutations(range(3)):
  idx=list(perm);x=p[idx];eta=d['eta']
  w=np.minimum(x,np.maximum(0.,eta-np.r_[0,np.cumsum(x)[:-1]]))
  W.append(d['alpha']*p+(1-d['alpha'])*w[np.argsort(idx)]/eta)
 W=np.unique(W,axis=0)
 n=d['T'];pen=d['theta']
def fast(x,m):
 # Group of m identical Euler factors q=(1,v). q^m computed in polar form.
 # The last axis is quaternion, middle axis indexes the three scenarios.
 h=len(m);u=x[:h];v=x[h:2*h]
 z=steps[None,:,:]*np.array([u,v,np.ones(h)]).T[:,None,:]
 r=np.linalg.norm(z,axis=-1); b=m[:,None]*np.arctan(r)
 amp=np.exp(.5*m[:,None]*np.log1p(r*r))
 co=amp*np.cos(b);si=amp*np.sin(b)/r
 dc=m[:,None]*(co-si)/(1+r*r)
 ds=(m[:,None]*(r*r*si+co)/(1+r*r)-si)/(r*r)
 levels=[np.concatenate([co[...,None],z*si[...,None]],axis=2)]
 a=levels[0]
 while len(a)>1:
  assert len(a)%2==0
  a=pt.pulse_product(a[1::2],a[::2]);levels.append(a)
 dot=a[0]@tq;loss=1-abs(dot)
 adj=-np.sign(dot)[None,:,None]*tq
 conj=np.array([1.,-1,-1,-1])
 for a in levels[-2::-1]:
  b=np.empty_like(a); b[1::2]=pt.pulse_product(adj,a[::2]*conj)
  b[::2]=pt.pulse_product(a[1::2]*conj,adj)
  adj=b
 beta=adj[...,0]*dc+np.sum(adj[...,1:]*z,axis=2)*ds
 g=(adj[...,1:]*si[...,None]+beta[...,None]*z)*steps[None,:,:]
 return loss,np.concatenate((g[:,:,0].T,g[:,:,1].T),axis=1)
def local(u,m,end,cycles):
 # Transformation x,y -> u0=x, u1=1-x+s*y. "y" is the scaled independent mismatch.
 h=len(m); s=1/np.sqrt(pen*m)
 B=np.eye(h);L=np.c_[-B,B*s,np.zeros(h)]
 def decode(a):return np.r_[a[:h],1-a[:h]+s*a[h:2*h]]
 def fun(a):
  if time.monotonic()>end:raise TimeoutError
  y=a[h:2*h];return a[-1]+y@y,np.r_[np.zeros(h),2*y,1.]
 def data(a):
  if not np.array_equal(a,cache[0]):
   l,g=fast(decode(a),m);g=np.c_[g[:,:h]-g[:,h:],g[:,h:]*s]
   cache[:]=[a.copy(),a[-1]-W@l,np.c_[-W@g,np.ones(len(W))]]
  return cache
 cache=[None,None,None]
 A=np.r_[u[0],(u.sum(axis=0)-1)/s,0.]
 A[-1]=(W@fast(decode(A),m)[0]).max()
 con=[LinearConstraint(L,-1.,0.),dict(type='ineq',fun=lambda a:data(a)[1],jac=lambda a:data(a)[2])]
 bounds=Bounds(np.r_[np.zeros(h),np.full(h+1,-np.inf)],np.r_[np.ones(h),np.full(h+1,np.inf)])
 a=minimize(fun,A,method='SLSQP',jac=True,bounds=bounds,constraints=con,options=dict(maxiter=cycles,ftol=1.e-13))
 z=np.clip(decode(a.x),0,1).reshape(2,h);loss=fast(z.ravel(),m)[0]
 val=max(W@loss)+pen*(m@((z.sum(axis=0)-1)**2))
 return val,z,loss
def lengths(h):return np.diff((np.arange(h+1)*n)//h)
def solve(d,dest,end):
 setup(d);rng=np.random.default_rng(310056)
 best=np.inf;elite=None
 for it in range(2000):
  if time.monotonic()>end:break
  h=8
  if it%3==0 and elite is not None:
   u=np.array([np.interp(np.arange(h)/h,np.arange(len(y))/len(y),y)for y in elite]);x=np.clip(u[0]+rng.normal(0,.12,h),0,1)
  else:x=rng.uniform(0,1,h)
  u=np.array([x,1-x])
  for h in (8,16,32,64,128):
   if time.monotonic()>end:break
   if u.shape[1]!=h:u=np.repeat(u,2,axis=1)
   m=lengths(h);val,u,l=local(u,m,end,210)
   if val>best+.0003 and h>=16:break
   if val<best-1.e-11:
    full=np.repeat(u,m,axis=1)
    tau,ex,_,_=pt.pulse_risk(d,l)
    doc=dict(pulse_schedule=pt.pulse_pack(full),objective_value=val,risk_threshold=tau,risk_excess=ex.tolist())
    rep=pt.pulse_check(d,doc)
    assert rep['passed'] and abs(rep['objective_recomputed']-val)<1.e-8
    tau,ex,risk,_=pt.pulse_risk(d,np.asarray(rep['scenario_losses']))
    value=float(d['alpha']*np.asarray(d['p'])@np.asarray(rep['scenario_losses'])+(1-d['alpha'])*risk+pen*(m@((u.sum(axis=0)-1)**2)))
    doc.update(objective_value=value,risk_threshold=tau,risk_excess=ex.tolist())
    assert pt.pulse_check(d,doc)['passed']
    if value<best:
     best=value;elite=u.copy()
     t=dest.with_suffix('.pulse31.tmp');t.write_text(json.dumps(doc,allow_nan=False));t.replace(dest)
     print('accepted',it,h,best,l,flush=True)
if __name__=='__main__':
 name,src,dest,secs=sys.argv[1:]
 assert name=='P0056-large'
 raw=Path(src).read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='3a1caccb92ddcd1a5ff1b8b3eab656e491ededb5bfd93821e618297b6165d295'
 end=min(float(os.getenv('OR_UNTIL','inf')),time.monotonic()+float(secs))-20
 try:solve(json.loads(raw),Path(dest),end)
 except TimeoutError:assert Path(dest).exists()

