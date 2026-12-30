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
PID='P0491'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
from pathlib import Path

from fractions import Fraction as F

import os,json,math,hashlib,random,sys,importlib.util,statistics,tempfile

from collections import Counter,defaultdict

from dataclasses import dataclass

def save(p,d):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(d,ensure_ascii=False,allow_nan=False,default=str,indent=1)+'\n');tmp.replace(p)

def num(x):
 if isinstance(x,F):return x
 if type(x)not in (str,int,float):raise ValueError('scalar')
 return F(str(x))

def inside(x,l,r=None):
 v=num(x)
 if v<l or (r is not None and v>r):raise ValueError('action outside original domain')
 return v

def must_fail(fn):
 try:fn()
 except (ValueError,TypeError,IndexError,KeyError,AssertionError,AttributeError):return True
 raise AssertionError('invalid policy passed')

def mc(draw,n=512,seed=510948):
 rng=random.Random(seed)
 vals=[float(draw(rng))for _ in range(n)]
 return dict(n=n,seed=seed,mean=statistics.fmean(vals),se=statistics.stdev(vals)/math.sqrt(n),scope='Monte Carlo diagnostic only, not a certificate')


ROOT=HERE
def source(n):return dict(input_path=INPUT,input_sha=sha(INPUT)),rd(INPUT),rd(RESULT)

def pinned(n):
 return dict(proof_sha='768e3fbf4ae2c6f999c2f01c14698a66a8c4cdf821b80a485fecb0414b2ff570',decision_sha='14eba70f60018f55f12b05d1807b00e68793c59784aa6d065ec4d1d21b6b08d8'),rd(INPUT),CANDIDATE,{'lower': 131.7933276935, 'upper': 131.9592055854}


from decimal import Decimal as Dec,localcontext

import subprocess,numpy as np

from scipy.integrate import quad

def DD(q):
 q=num(q);return Dec(q.numerator)/Dec(q.denominator)

class Bayes:
 def __init__(self):
  d,x,s,h=pinned(491)
  self.d=d;self.x=x;self.s=s;self.h=h;self.C=x['inventory'];self.prices=list(map(float,s['prices_inventory_1_to_K']))
  self.alpha,self.a,self.b,self.mu=[float(num(x[k]))for k in ['alpha_per_day','gamma_shape','gamma_rate_days','wtp_exponential_mean_USD']]
  self.rates=[self.alpha*math.exp(p/self.mu) for p in self.prices]
 def certify(self):
  x=self.x
  # Verify stock schedule lower by positive interval arithmetic. Per-state super-solution V_i >= mu * lambda/alpha * exp(-1-(V_i-V_prev)/mu).
  with localcontext()as ctx:
   ctx.prec=65
   mu=DD(x['wtp_exponential_mean_USD']);alpha=DD(x['alpha_per_day'])
   a=num(x['gamma_shape']);b=num(x['gamma_rate_days'])
   assert a>1 and b>0 and alpha>0 and mu>0
   lm=DD(a/b).next_plus();q=DD(b/(a-1)).next_plus()
   low=up=Dec(0);vec=[]
   for pp in self.s['prices_inventory_1_to_K']:
    p=Dec(pp);assert p>0
    factor=((p/mu).next_plus().exp().next_plus()*alpha).next_plus()
    low=((low+p).next_minus()/(1+(q*factor).next_plus()).next_plus()).next_minus()
    lo=up;hi=up+1000
    def rhs(v):
     zz=(-1-((v-up).next_minus()/mu).next_minus()).next_plus()
     return (((mu*lm).next_plus()/alpha).next_plus()*zz.exp().next_plus()).next_plus()
    for _ in range(175):
     m=(lo+hi)/2
     if m>=rhs(m):hi=m
     else:lo=m
    r=hi.quantize(Dec('1e-22'))+Dec('1e-22')
    assert r>=rhs(r) and r>=up
    vec.append(str(r));up=r
   L=num(self.h['lower']);U=num(self.h['upper']);assert len(vec)==self.C and L<=F(low) and U>=F(up) and 0<L<=U<L*F(101,100)
  return dict(lower=float(L),upper=float(U),gap=float((U-L)/L),super_sequence_USD=vec,lower_check=str(low),decision='Bayes.feedback, continuous state (x,a,b,w); baseline prices define the analytic lower potential only.',old_certificate_sha256=self.d['proof_sha'])
 def fixed(self,x,q):
  # f_x(q) and derivative, q=E[1/lambda|data].
  f=df=0.
  for j in range(x):
   e=1+self.rates[j]*q
   f=(self.prices[j]+f)/e
   df=(df-self.rates[j]*f)/e
  return f,df
 def feedback(self,x,a,b,w):
  if not x:return math.inf
  A=a[0];B=b[0];q=B/(A-1);f,df=self.fixed(x,q)
  return max(0.,self.mu+f-self.fixed(x-1,B/A)[0]-B/A*df/(A-1))
 def simulate(self,rule,rng):
  a,b=self.a,self.b;t=gross=0.
  for x in range(self.C,0,-1):
   def price(v):
    p=float(rule(x,(a,),(b+v,),(1.,)))
    if not math.isfinite(p):raise ValueError('nonfinite at positive stock')
    return p
   # Conditional Gamma predictive survival in exposure, no observations of nonbuyers.
   u=b*math.expm1(rng.expovariate(a))
   dt,err=quad(lambda v:math.exp(max(0,price(v))/self.mu),0,u,epsrel=1.e-9)
   if not math.isfinite(dt)or err>1.e-6*max(1,dt):raise ValueError('unresolved exposure integral')
   t+=dt;gross+=math.exp(-self.alpha*t)*price(u)
   b+=u;a+=1
  if rule(0,(a,),(b,),(1.,))!=math.inf:raise ValueError('zero-stock price must be +infinity')
  return gross
 def run(self):
  p=self.certify()
  fees=[self.feedback(self.C,(self.a,),(self.b+k,),(1.,))for k in (0,.01,.2)]
  assert len(set(fees))==3
  obs=dict(continuous_exposures=[0,.01,.2],prices=fees,malformed_quote_rejected=must_fail(lambda:self.simulate(lambda *a:float('inf'),random.Random(7))),stockout_quote_rejected=must_fail(lambda:self.simulate(lambda *a:10,random.Random(7))),negative_prices_allowed=self.simulate(lambda x,*a:-1 if x else math.inf,random.Random(7))<0,diagnostic=mc(lambda r:self.simulate(self.feedback,r),1024))
  info(491,obs,p,'K=1 不变。后验连续反馈及全策略上界均有解析证明。指数时钟抽测使用数值积分，独立于认证上下界。')


def replay(x,d,folder):
 global CANDIDATE
 CANDIDATE=d
 if PID=='P0486':
    assert d['file']=='policy.bin' and sha(folder/'policy.bin')==d['sha256']
    CANDIDATE=folder/'policy.bin'
    z=Milestones().certify()
 else:z=Bayes().certify()
 return dict(value=None,lower=str(z['lower']),upper=str(z['upper']))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
