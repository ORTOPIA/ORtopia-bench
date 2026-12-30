from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0518-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0518-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0518'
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


from decimal import Decimal as Dec,localcontext

from itertools import combinations,combinations_with_replacement

from scipy.special import expit

import numpy as np

N=10**18

def floor(x):return x.numerator//x.denominator

def logit(arg):
 # arg is exact rational with terminating expansion shorter than 75 digits.
 z=Dec(arg.numerator)/arg.denominator
 assert F(z)==arg
 E=(-z).exp()
 return floor(F(N)/(1+F(E.next_plus()))),-floor(-F(N)/(1+F(E.next_minus())))

def opt(a,b):
 # Locate a continuous stationary point and enclose it by finite rational prices.
 lo=0;hi=128
 for _ in range(65):
  mid=(lo+hi)/2
  if 1+math.exp(float(a)-float(b)*mid)>float(b)*mid:lo=mid
  else:hi=mid
 p=F(round(mid*10**7),10**7)
 d=F(1,10**7)
 assert 0<p-d<p+d<128
 qL=logit(a-b*(p-d));qH=logit(a-b*(p+d))
 assert (N-qL[0])*b*(p-d)<N and (N-qH[1])*b*(p+d)>N
 return p,(p+d)*qL[1]/N

def curvature(lo,hi):
 # Uniform lower factor on scalar relative entropy / square-root distance.
 assert 0<lo<=hi<N
 u=max(F(hi,lo),F(N-lo,N-hi))
 t=F(max(101,-floor(-100*u)),100)
 z=Dec(t.numerator)/t.denominator
 assert F(z)==t
 val=(t-1-F(z.ln().next_plus()))/(F(z.sqrt().next_plus())-1)**2
 return floor(N*val)

def delta(p,q):
 # Enclose squared difference of square roots from below with rational arithmetic.
 l,r=p;s,t=q
 if s>r:return max(0,math.isqrt(s*N)-math.isqrt(r*N)-1)**2
 if l>t:return max(0,math.isqrt(l*N)-math.isqrt(t*N)-1)**2
 return 0

def certify():
 d,_,_=source(518)
 x=json.loads(Path(d['input_path']).read_bytes(),parse_float=Dec)
 hyp=x['hypotheses'];m=len(hyp);n=len(x['items']);V=[p['views']for p in x['items']];T=x['T']
 pr=[F(z)for z in x['priors']]
 assert pr==[F(1,m)]*m and x['price_lower']==0 and x['price_upper']==128
 assert (m,n,T)==(8,65,48012) and sum(V)==T and min(V)>0
 theta=[list(map(F,v))for v in x['component_parameters']]
 sep=min(sum((u-v)**2 for u,v in zip(a,b))for a,b in combinations(theta,2))
 norm=max(sum(u*u for u in a)for a in theta)
 assert sep>=F(x['gamma'])**2 and norm<=F(x['parameter_bound'])**2
 assert all(len(row)==n and set(row)==set(range(len(theta)))for row in hyp)
 assert all(abs(v['context'])<=1 and v['index']==j for j,v in enumerate(x['items']))
 with localcontext()as ctx:
  ctx.prec=85
  P=[[None]*n for _ in hyp]
  R={p:[0]*m for p in combinations(range(m),2)};D=[[F()for j in hyp]for i in hyp]
  U=L=F()
  for u,v in enumerate(V):
   z=F(x['items'][u]['context'])
   params=[(a+b*z,-c)for a,b,c in (theta[row[u]]for row in hyp)]
   records=[opt(a,b)for a,b in params]
   prices=[p for p,_ in records]
   H=[[logit(a-b*p)for a,b in params]for p in prices]
   for i,(p,up) in enumerate(records):
    P[i][u]=p
    L+=v*pr[i]*p*H[i][i][0]/N;U+=v*pr[i]*up
   for k,pk in enumerate(prices):
    e=H[k];lo=min(a for a,b in e);hi=max(b for a,b in e)
    c=curvature(lo,hi)
    for i,j in R:
     # Lower bound on the sum of weighted squared Hellinger distances of the purchase and nonpurchase.
     if hyp[i][u]==hyp[j][u]:continue
     f,g=e[i],e[j];ff=(N-f[1],N-f[0]);gg=(N-g[1],N-g[0])
     R[i,j][k]+=v*c*(delta(f,g)+delta(ff,gg))
    for j,pj in enumerate(prices):
     if pk!=pj:D[k][j]+=F(v,N)*(pj*H[j][j][1]-pk*H[k][j][0])
  coeff=[]
  for idx in combinations_with_replacement(range(m),3):
   # Homogenize the quadratic period loss by sum(pi)=1. For repeated indices, count distinct linear factors only.
   if idx[0]==idx[-1]:continue
   gain=loss=F()
   for k in sorted(set(idx)):
    ij=list(idx);ij.remove(k);i,j=ij
    if i==j:continue
    gain+=F(R[i,j][k],N**3)
    loss+=D[i][j]+D[j][i]
   assert gain>0 and 0<=loss<=54*gain
   coeff.append(dict(indices=idx,regret_upper=loss,information_lower=gain,ratio=float(loss/gain)))
  assert len(coeff)==112 and F(Dec(m).ln().next_plus())<F(2079442,10**6)
  L0=L-54*F(2079442,10**6)
  low=F(floor(L0*10**6),10**6);up=F(-floor(-U*10**6),10**6)
  assert 0<low<=up<low*F(101,100)
 folder=WORK
 solution=dict(problem='P0518',instance_sha256=d['input_sha'],price_table=P,policy='After every observed view apply the exact likelihood to all eight weights using its actual posted price and purchase indicator. Draw one catalog from this posterior independently of the environment, post its whole row, then observe the view and purchase. No access to the true latent catalog.',components='Only the stated finite catalog prior is used, no latent index.',prices_unit='USD')
 sol=folder/'solution.json';save(sol,solution)
 cf=folder/'coefficients.json';save(cf,coeff)
 proof=dict(lower=float(low),upper=float(up),relative_gap=float((up-low)/low),lower_exact=low,upper_exact=up,full_information_discrete_lower=L,full_information_upper=U,entropy_multiplier=54,entropy_upper='2079442/1000000',max_ratio=max(p['ratio']for p in coeff),coefficient_count=len(coeff),coefficient_sha256=sha(cf),decision_sha256=sha(sol),class_prior=pr,history_cap=None,cluster_min_sq=sep,cluster_max_norm_sq=norm,scope='Expected revenue over the given prior. Calibration and external causal identification are separate. No finite posterior compression.')
 return proof,solution

@dataclass(frozen=True,slots=True)
class Event:
 t:int
 posted:tuple
 viewed:int
 sale:int
 previous:object

class PosteriorSampling:
 def __init__(self,x,solution,seed):
  # Public prior forecasts and the independent policy seed only.
  h=np.array(x['hypotheses'])
  self.theta=np.array(x['component_parameters'])[h]
  self.scores=np.log(np.array(x['priors']))
  self.prices=tuple(tuple(float(num(p)) for p in v)for v in solution['price_table'])
  self.rng=np.random.default_rng(seed)
  self.last=None
 def __call__(self,t,contexts,past):
  if past is not None:
   assert past.t==t-1 and past.previous is self.last
   j=past.viewed;px=past.posted[j];q=self.theta[:,j]
   v=q[:,0]+q[:,1]*contexts[j]+q[:,2]*px
   self.scores-=np.logaddexp(0.,-v if past.sale else v)
   self.last=past
  # No clipped probabilities, no truncation to counts. Gumbel-max samples from unnormalized log weights.
  k=int(np.argmax(self.scores+self.rng.gumbel(size=len(self.scores))))
  return self.prices[k]

def quotes(x,rule,t,contexts,history):
 p=tuple(rule(t,contexts,history))
 if len(p)!=len(contexts) or any(type(v)not in (int,float,F)or not x['price_lower']<=v<=x['price_upper']for v in p):raise ValueError('all products must have valid prices before view')
 return p

def simulate(x,rule,seed):
 env=random.Random(seed)
 latent=env.choices(x['hypotheses'],x['priors'])[0]
 rows=x['items'];context=tuple(v['context']for v in rows)
 import itertools,bisect
 q=tuple(itertools.accumulate(v['views']for v in rows))
 past=None;ys=0;revenue=0.
 for t in range(1,x['T']+1):
  p=quotes(x,rule,t,context,past)
  j=bisect.bisect(q,env.randrange(q[-1]))
  a,b,c=x['component_parameters'][latent[j]]
  y=int(env.random()<expit(a+b*context[j]+c*float(p[j])))
  past=Event(t,p,j,y,past)
  ys+=y;revenue+=float(p[j])*y
 return dict(T=past.t,posted_count=len(past.posted)*past.t,bought=ys,no_purchase=past.t-ys,revenue=revenue,environment_seed=seed,scope='Single complete trajectory, diagnostic only')


def replay(x,d,folder):
 global WORK
 with tempfile.TemporaryDirectory()as td:
  WORK=Path(td);proof,solution=certify()
  assert [[F(v)for v in row]for row in solution['price_table']]==[[F(v)for v in row]for row in d['price_table']]
  return dict(value=None,lower=str(proof['lower_exact']),upper=str(proof['upper_exact']))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
