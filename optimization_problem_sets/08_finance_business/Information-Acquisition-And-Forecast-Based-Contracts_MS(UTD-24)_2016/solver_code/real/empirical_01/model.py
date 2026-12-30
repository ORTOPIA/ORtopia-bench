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
RESULT=ANSWER/'bounds.json'
PID='P0472'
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



from scipy.special import ndtr,ndtri

from scipy.optimize import brentq,minimize_scalar

from scipy.integrate import quad

import numpy as np,heapq

def pdf(x):return math.exp(-x*x/2)/math.sqrt(2*math.pi)

def a472(c):
 x=c.x;V=x['sigma_theta2'];K=x['information_cost_scale'];M=x['mu_theta'];noise=x['sigma_eps2']
 delta=x['c_prime']-x['v'];rho=delta*pdf(ndtri((x['c_prime']-x['c'])/delta))
 F=lambda s:K*(1/s-1)
 risk=lambda s:rho*math.sqrt(noise+V*s*s)
 def target(s):return K*math.sqrt((1-s*s)/V)/s**3
 @lru_cache(None)
 def proj(s):
  if s==1:return 0.,0.
  d=target(s);t=brentq(lambda z:z*ndtr(1/z)-d,d,2*d,xtol=1e-14)
  loss=t*t*(ndtr(1/t)-pdf(1/t)/t)+ndtr(-1/t)
  return .5*loss,t
 def score(s):return M+.5-risk(s)-F(s)-proj(s)[0]
 s=minimize_scalar(lambda v:-score(v),bounds=(.001,1.),method='bounded',options=dict(xatol=1e-13)).x
 best=score(s)
 # Both information cost and least-square penalty decrease with s; risk increases.
 def upper(l,r):return M+.5-risk(l)-F(r)-proj(r)[0]
 queue=[(-upper(0.,1.),0.,1.)];n=0
 while -queue[0][0]-best>1.e-7:
  _,l,r=heapq.heappop(queue);mid=(l+r)/2;n+=1
  if score(mid)>best:s=mid;best=score(mid)
  for a,b in [(l,mid),(mid,r)]:heapq.heappush(queue,(-upper(a,b),a,b))
 t=proj(s)[1];sd=math.sqrt(V*(1-s*s));b=t/sd
 # U(y)=base + positive_part(1+b(y-M))^2/(2b). Profit at the target binds IR.
 def meanextra(v):
  q=b*math.sqrt(V*(1-v*v))
  return ((1+q*q)*ndtr(1/q)+q*pdf(1/q))/(2*b) if q else 1/(2*b)
 base=F(s)-meanextra(s)
 def U(y):return base+max(0,1+b*(y-M))**2/(2*b)
 def menu(y):
  a=max(0,1+b*(y-M));return a,U(y)-a*(y+a/2)
 def test(y,z):
  a,beta=menu(z);return U(y)-a*(y+a/2)-beta
 ds=minimize_scalar(lambda v:F(v)-base-meanextra(v),bounds=(1e-5,1),method='bounded',options=dict(xatol=1e-12))
 assert abs(ds.x-s)<1e-6 and abs(ds.fun)<1e-9
 for i in (-100,-10,0,2,10,100):
  for j in (-100,-1,0,1,12,100):assert test(M+i*sd,M+j*sd)>-1e-8
 def direct(z):
  y=M+sd*z;a,beta=menu(y)
  return pdf(z)*(y+a-a*a/2-U(y)-risk(s))
 breaks=sorted(set([-np.inf,-1/t,-12.,-5.,0.,5.,12.,np.inf]))
 actual=sum(quad(direct,i,j,epsabs=1e-12,epsrel=1e-12)[0]for i,j in zip(breaks,breaks[1:]))
 assert abs(actual-best)<2e-8,(best,actual,t,s)
 old=25.88951932931204
 report=dict(commission='max(0,1+slope*(report-mu_theta))',transfer='base+commission**2/(2*slope)-commission*(report+commission/2)',slope=b,base=base,sigma=s,primal=actual,upper_numeric=-queue[0][0],intervals=n+1,registered=old)
 return report
 return c.record('verified','从所有满足真报的菜单推导全域上界，再由截断仿射佣金实现。不限制误差函数族。解析核对全域信息获取、参与与真报。数值误差未作机器向外取整。',['两层全域推导','直接积分','精度最佳响应','偏报检验'],**report)


class Problem:
 def __init__(self,x,d,path):self.x=x;self.s=d;self.dir=path
 def record(self,status,meaning,tests,**kw):return kw
def replay(x,d,folder):
 with tempfile.TemporaryDirectory()as td:
    n=472;out=a472(Problem(x,d.get('finite',d),P(td)))
    if n==472:
        for k in ('commission','transfer','slope','sigma','base'):assert d[k]==out[k]
        return out['primal']
    file='bvp16.npz' if n==467 else 'diffusion169.npz'
    assert d['policy'if n==467 else 'diffusion']==file
    with np.load(folder/file)as a,np.load(P(td)/file)as b:
        assert all(np.allclose(a[k],b[k],atol=1e-7,rtol=1e-7)for k in b.files)
    return out['runs'][-1]['ergodic'] if n==467 else float(out['finite'])
if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
