from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'empirical_01'
ANSWER=PROJECT/'solutions'/'real'/'empirical_01'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0507'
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

from finite import evaluate as finite_score


import numpy as np

from scipy.special import betainc,betaln

from scipy.optimize import brentq,minimize_scalar

from scipy.integrate import quad,solve_bvp,solve_ivp

from scipy.sparse import coo_matrix,eye

from scipy.sparse.linalg import spsolve

def num(v):return float(Q(v))

def arr(v):return np.array(list(map(num,v)))

def control507(y,v):
 y=np.asarray(y,dtype=float);q=y.sum(axis=0).clip(min=0)
 require(np.all((np.array(v)>=0)&(np.array(v)<=1)),'waiting split')
 return y-np.stack((v*q,(1-v)*q))

def a507(c):
 x=c.x
 reg=finite_score(x,c.s)
 mu,g,lam,h,p=[arr(x[k])for k in ('service_rates','abandonment_rates','arrival_rates','holding_costs','abandonment_penalty')]
 N=x['number_of_servers'];work=lam/mu;z=work/sum(work);theta=(N-sum(work))/math.sqrt(N)
 a=num(x['discount_per_minute']);cc=h+p*g
 def gen(state,v):
  u=control507(state,v);w=state-u
  assert w.min()>=-1e-12 and np.max(abs(u.sum(axis=0)-np.minimum(state.sum(axis=0),0)))<1e-10
  return (-theta*mu[:,None]-g[:,None]*w-mu[:,None]*u),cc@w
 refuse(lambda:control507([1,1],-.01))
 gen(np.array([[2.,-1.,3.],[-1.,-1.,2.]]),np.array([.37,.5,.8]))
 def solve(B,m):
  axis=np.linspace(-B,B,m);step=axis[1]-axis[0];J=m*m;idx=np.arange(J);S=np.array(np.meshgrid(axis,axis,indexing='ij')).reshape(2,J)
  def generator(v):
   drift,cost=gen(S,v);r=[];s=[];d=[]
   for i,stride in enumerate([m,1]):
    for sign in (-1,1):
     use=sign*S[i]<B;rate=mu[i]*z[i]/step**2+np.maximum(sign*drift[i,use],0)/step
     rows=idx[use];r.extend([rows,rows]);s.extend([rows+stride*sign,rows]);d.extend([rate,-rate])
   A=coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(s))),shape=(J,J)).tocsr()
   assert abs(A.sum(axis=1)).max()<1e-9
   return A,cost
  A,c0=generator(0.);D,c1=generator(1.);u=np.zeros(J)
  for k in range(100):
   G=A+(D-A).multiply(u[:,None]);values=spsolve(a*eye(J,format='csr')-G,c0+u*(c1-c0))
   b0,b1=A@values+c0,D@values+c1
   residual=float(np.max(abs(a*values-np.minimum(b0,b1))))
   if residual<1e-8:break
   u=(b1<b0-1e-11).astype(float)
  assert residual<1e-8
  np.savez(c.dir/f'diffusion{m}.npz',axis=axis,values=values.reshape(m,m),first_wait_share=u.reshape(m,m))
  return dict(box=B,mesh=m,iteration=k,residual=residual,value_at_zero=values[J//2],class0=int(sum(u)),class1=int(sum((S.sum(axis=0)>1e-7)&(u==0))))
 assert x['diffusion_start']==[0,0]
 return c.record('verified','保留有限系统原核验。扩散式16在任意实状态接收完整等待份额。连续算子对份额仿射，逐状态比较两个端点。网格值只作数值近似。',['原有限系统回归','负比例拒绝','混合份额','生成矩阵行和','两次加密'],finite=str(reg),diffusion=[solve(10,81),solve(12,121),solve(14,169)])


class Problem:
 def __init__(self,x,d,path):self.x=x;self.s=d;self.dir=path
 def record(self,status,meaning,tests,**kw):return kw
def replay(x,d,folder):
 with tempfile.TemporaryDirectory()as td:
    n=507;out=a507(Problem(x,d.get('finite',d),P(td)))
    if n==472:
        for k in ('commission','transfer','slope','sigma','base'):assert d[k]==out[k]
        return out['primal']
    file='bvp16.npz' if n==467 else 'diffusion169.npz'
    assert d['policy'if n==467 else 'diffusion']==file
    with np.load(folder/file)as a,np.load(P(td)/file)as b:
        assert all(np.allclose(a[k],b[k],atol=1e-7,rtol=1e-7)for k in b.files)
    return out['runs'][-1]['ergodic'] if n==467 else float(out['finite'])
if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
