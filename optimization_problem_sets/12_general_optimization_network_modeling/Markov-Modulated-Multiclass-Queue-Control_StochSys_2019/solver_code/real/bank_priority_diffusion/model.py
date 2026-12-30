from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'bank_priority_diffusion'
ANSWER=PROJECT/'solutions'/'real'/'bank_priority_diffusion'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0467'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import tempfile, numpy as np
from fractions import Fraction as Q
from functools import lru_cache
require=need
def refuse(call):
 try:call()
 except (ValueError,AssertionError,KeyError,TypeError,IndexError): return True
 raise RuntimeError('rejected-case test failed')



import numpy as np

from scipy.special import betainc,betaln

from scipy.optimize import brentq,minimize_scalar

from scipy.integrate import quad,solve_bvp,solve_ivp

from scipy.sparse import coo_matrix,eye

from scipy.sparse.linalg import spsolve

def num(v):return float(Q(v))

def arr(v):return np.array(list(map(num,v)))

def dynamics467(x,state,action):
 u=np.array(action);y=np.array(state)
 require(y.shape==u.shape==(2,) and np.all(np.isfinite(y)) and min(u)>=0 and abs(sum(u)-1)<1e-12,'simplex')
 w=max(sum(y),0)*u
 return arr(x['ell'])-num(x['mu'])*(y-w)-arr(x['gamma'])*w,num(x['c'])*np.linalg.norm(w)**x['m']

def a467(c):
 x=c.x;assert x['ell']==[0,0] and x['m']==2 and x['c']==1
 mu=num(x['mu']);g0,g1=arr(x['gamma'])/mu;d=g0-g1
 scale=sum(num(z)for r in x['covariance']for z in r)/(2*mu)
 root=math.sqrt(math.pi/2);g=lambda u:g1+u*d;cost=lambda u:u*u+(1-u)**2
 slope=minimize_scalar(lambda u:cost(u)/g(u),bounds=(0,1),method='bounded').fun
 def opt(z,y):return np.clip(.5+d*y/(4*np.maximum(1e-50,z)),0,1)
 def approx(B):
  def ode(z,y,p):
   u=opt(z,y[0]);return np.array([p[0]+g(u)*z*y[0]-z*z*cost(u)])
  def bc(l,r,p):return [l[0]-p[0]*root,r[0]-B*slope]
  mesh=np.linspace(0,B,301)
  obj=solve_bvp(ode,bc,mesh,np.array([mesh*slope+root]),p=[1],tol=2e-8,max_nodes=20000)
  assert obj.success
  def feedback(z):
   if z<=0:return .5
   return float(opt(z,obj.sol(z)[0] if z<=B else z*slope))
  def flows(z,y):
   u=feedback(z)
   return [-g(u)*z*y[0],y[0],z*z*cost(u)*y[0]]
  sol=solve_ivp(flows,[0,B],[1.,root,0.],atol=2e-12,rtol=2e-12,max_step=.05)
  density,mass,total=sol.y[:,-1]
  for z in np.linspace(.01,B,257):
   v=obj.sol(z)[0];y=feedback(z);H=lambda u:z*z*cost(u)-g(u)*z*v
   assert H(y)<=min(H(np.linspace(0,1,61)))+1e-10
   b,r=dynamics467(x,[2,z*math.sqrt(scale)-2],[y,1-y])
   assert abs(sum(b)/math.sqrt(scale)/mu+g(y)*z)<1e-9 and abs(r/scale-z*z*cost(y))<1e-8
  assert abs(obj.p[0]-total/mass)<1e-6
  np.savez(c.dir/f'bvp{B}.npz',z=obj.x,y=obj.y,gradient=obj.yp,d=d,slope=slope,scale=scale)
  return dict(boundary=B,ergodic=scale*obj.p[0],independent_integral=scale*total/mass,density_at_cutoff=density,shares=[feedback(z)for z in [.01,.5,1,3,7]])
 refuse(lambda:dynamics467(x,[0,0],[1.1,-.1]))
 a,b=approx(12),approx(16);assert abs(a['ergodic']-b['ergodic'])<1e-6
 return c.record('verified','利用两类服务率相同，将任意适应控制的总量方程精确投影。HJB 每点在完整单纯形取极小，取消阈值和精度限制。数值解用两个远端位置和独立稳态积分核对。',['单纯形拒绝','漂移和成本回代','逐点极小','两次积分'],runs=[a,b])


class Problem:
 def __init__(self,x,d,path):self.x=x;self.s=d;self.dir=path
 def record(self,status,meaning,tests,**kw):return kw
def replay(x,d,folder):
 with tempfile.TemporaryDirectory()as td:
    n=467;out=a467(Problem(x,d.get('finite',d),P(td)))
    if n==472:
        for k in ('commission','transfer','slope','sigma','base'):assert d[k]==out[k]
        return out['primal']
    file='bvp16.npz' if n==467 else 'diffusion169.npz'
    assert d['policy'if n==467 else 'diffusion']==file
    with np.load(folder/file)as a,np.load(P(td)/file)as b:
        assert all(np.allclose(a[k],b[k],atol=1e-7,rtol=1e-7)for k in b.files)
    return out['runs'][-1]['ergodic'] if n==467 else float(out['finite'])
if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
