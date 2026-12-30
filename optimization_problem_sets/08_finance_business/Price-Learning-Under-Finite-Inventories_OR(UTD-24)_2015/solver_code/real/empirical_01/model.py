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
PID='P0517'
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
N=10**18
def floor(x):return x.numerator//x.denominator

def logit(arg):
 # arg is exact rational with terminating expansion shorter than 75 digits.
 z=Dec(arg.numerator)/arg.denominator
 assert F(z)==arg
 E=(-z).exp()
 return floor(F(N)/(1+F(E.next_plus()))),-floor(-F(N)/(1+F(E.next_minus())))





from decimal import localcontext

from functools import lru_cache

U=10**6

M=10**15

def hh(t,prices,observed,C,S):
 # Strategy can inspect every posted and observed pair. No beta is provided.
 if len(prices)!=t or len(observed)!=t:raise ValueError('history length')
 q,j=divmod(t,S)
 return q,j,C-sum(observed[q*S:t]),sum(observed[::S])

class Pricing:
 def __init__(self,x,s):
  u=s['decisions']['policy']
  self.C=x['C'];self.S=x['S'];self.T=x['T']
  self.d=round(U*u['adjustment']);self.q=round(U*x['observed_price']);self.k=round(U*u['slope'])
  self.l,self.h=[round(U*j) for j in x['observed_price_range']]
  self.lo,self.hi=round(U*x['p_l']),round(U*x['p_h'])
  assert self.lo<=self.l<self.q<self.h<=self.hi
 def micro(self,q,j,c,z):
  n=q+(j>0)
  if c==0:return self.q
  assert 0<=z<=n
  denom=max(1,n)*self.C*self.S
  numer=self.d*(2*z-n)*self.C*self.S+self.k*((self.S-j)*self.C-c*self.S)*max(1,n)
  return max(self.l,min(self.h,self.q+(numer+denom//2)//denom))
 def __call__(self,t,prices,observed):
  return F(self.micro(*hh(t,prices,observed,self.C,self.S)),U)

def path(x,rule,rng):
 C,S,T=x['C'],x['S'],x['T']
 a,b=x['environment']['beta_true'];pl,ph=num(x['p_l']),num(x['p_h'])
 h=[];d=[];earned=F()
 for t in range(T*S):
  if t%S==0:c=C
  p=inside(rule(t,tuple(h),tuple(d)),pl,ph)
  y=int(c>0 and rng.random()<1/(1+math.exp(-a-b*float(p))))
  h.append(p);d.append(y);earned+=p*y;c-=y
 return float(earned)

def certify(x,rule):
 C,S,T=x['C'],x['S'],x['T']
 a,b=map(num,x['environment']['beta_true']);b=-b
 assert b>0 and C>=1 and S>1
 assert all(num(l)<=v<=num(u)for l,v,u in zip(x['beta_l'],[a,-b],x['beta_u']))
 pl,ph=map(num,[x['p_l'],x['p_h']]);assert pl<=F(rule.l,U)<=F(rule.h,U)<=ph
 @lru_cache(None)
 def prob(p):
  return logit(a-b*F(p,U))
 def lower(p,jump,stay):
  assert rule.lo<=p<=rule.hi
  ql,qu=prob(p);dif=jump+p*(M//U)-stay
  return stay+dif*(ql if dif>=0 else qu)//N
 @lru_cache(None)
 def gain(D):
  # For b>0, derivative sign is sign(1+exp(a-b*p)-b*(p-D)).
  D=F(D,M)
  l,h=float(pl),float(ph)
  for _ in range(54):
   m=(l+h)/2
   if 1+math.exp(float(a)-float(b)*m)>float(b)*(m-float(D)):l=m
   else:h=m
  q=F(round(m*10**10),10**10)
  l=max(pl,q-F(1,10**9));r=min(ph,q+F(1,10**9))
  q0=logit(a-b*l);q1=logit(a-b*r)
  assert pl<=l<=r<=ph
  assert l==pl or (N-q0[0])*b*(l-D)<=N
  assert r==ph or (N-q1[1])*b*(r-D)>=N
  return -floor(-M*max(0,r-D)*q0[1]/N)
 with localcontext()as ctx:
  ctx.prec=85
  # Remaining season lower bound by exact compressed recursion for this specific rule.
  base=[0]*(T+1);updates=0
  for q in reversed(range(T)):
   table=[]
   for z in range(q+2):
    V=[base[z]]*(C+1)
    for j in range(S-1,0,-1):
     V=[V[0]]+[lower(rule.micro(q,j,c,z),V[c-1],V[c]) for c in range(1,C+1)]
     updates+=C
    table.append(V)
   base=[lower(rule.micro(q,0,C,z),table[z+1][C-1],table[z][C]) for z in range(q+1)]
   updates+=q+1
  # Giving the evaluator's beta to an oracle and relaxing over all continuous prices yields a universal upper bound.
  V=[0]*(C+1)
  for j in range(S):
   V=[0]+[V[c]+gain(V[c]-V[c-1])for c in range(1,C+1)]
  L=F(base[0],M);H=F(T*V[C],M)
  assert 0<L<=H<L*F(101,100)
  return dict(lower_exact=L,upper_exact=H,lower=float(L),upper=float(H),relative_gap=float((H-L)/L),lower_updates=updates,continuous_states=S*C,root_checks= gain.cache_info().misses,policy_probability_enclosures=prob.cache_info().misses,method='Full visible history interface. Candidate tracks all season opening indicators and inventory. Only oracle upper bound uses the true beta for price choice.')


def replay(x,d,folder):
 v=d['coefficients_micro'];rule=Pricing(x,dict(decisions=dict(policy=dict(adjustment=v['d']/U,slope=v['k']/U))))
 assert rule.__dict__==v
 a=certify(x,rule)
 return dict(value=None,lower=str(a['lower_exact']),upper=str(a['upper_exact']))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
