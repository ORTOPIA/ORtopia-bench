from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'field_case_20261207'
ANSWER=PROJECT/'solutions'/'real'/'field_case_20261207'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0522'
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


OFF='model p_infty'

@dataclass(frozen=True)
class Limits:
 lower_slope:F
 upper_slope:F
 minimum_peak:F
 p_infty:object
 def check(self,x):
  if not 0<self.lower_slope<=self.upper_slope or self.minimum_peak<=0:raise ValueError('invalid assumption 1 constants')
  if self.p_infty<x['price_interval_cents'][1]:raise ValueError('incompatible shutoff')

class Segments:
 # Exact admissibility for witnesses with piecewise-affine inverse demand. Not a discretization of nature.
 def __init__(self,x,limits,price_rate):
  self.limits=limits;limits.check(x)
  lo,hi=x['price_interval_cents']
  p=tuple((num(p),num(q))for p,q in price_rate)
  if p[0][0]!=lo or p[-1][0]!=hi or p[-1][1]<0 or p[0][1]>x['max_rate']:raise ValueError('endpoints or maximum rate')
  if limits.p_infty==hi and p[-1][1]!=0:raise ValueError('positive shutoff intensity')
  self.p=p
  lines=[];deriv=None
  for (u,b),(v,a) in reversed(list(zip(p,p[1:]))):
   if b<=a or v<=u:raise ValueError('monotonicity')
   k=(b-a)/(v-u)
   if k<limits.lower_slope or k>limits.upper_slope:raise ValueError('slope bounds')
   # price(l)=A-B*l, r'(l)=A-2B*l must not jump up at a knot.
   B=1/k;A=u+B*b
   if deriv is not None and deriv<A-2*B*a:raise ValueError('nonconcave revenue rate')
   deriv=A-2*B*b;lines.append((a,b,A,B))
  self.lines=tuple(lines)
  if self.best(x['max_rate'])<limits.minimum_peak:raise ValueError('revenue floor')
 def best(self,maxmean):
  # Extension from no demand to the lowest rate uses the high price and shutoff mixture.
  val=min(maxmean,self.p[-1][1])*self.p[-1][0]
  for a,b,A,B in self.lines:
   if maxmean<a:continue
   q=max(a,min(maxmean,b,A/(2*B)));val=max(val,q*(A-B*q))
  return val
 def __call__(self,p):
  if p==OFF:return 0
  for (a,y),(b,z) in zip(self.p,self.p[1:]):
   if a<=p<=b:return y+(p-a)*(z-y)/(b-a)
  raise ValueError('witness outside price range')

def realization(x,seller,nature,rng):
 # Nature can be any exogenously supplied admissible rate function.
 # The policy sees past sales at their actual prices. Its own past paths can be reconstructed from its rule and seed.
 T=x['horizon_weeks'];k=x['inventory'];M=x['max_rate'];l,h=x['price_interval_cents'];t=0;history=[]
 while True:
  t+=rng.expovariate(M)
  if t>=T:break
  p=seller(t,k,tuple(history))
  if p==OFF:continue
  if k<=0:raise ValueError('missing shutoff after stockout')
  p=inside(p,l,h);r=inside(nature(p),0,M)
  if rng.random()*M<float(r):
   history.append((t,p));k-=1
   if not k and seller(t,0,tuple(history))!=OFF:raise ValueError('no shutoff')
 return sum(p for t,p in history)





from decimal import Decimal as D,localcontext

def limits(x):
 assert x['p_infty']=='infinity'
 L=Limits(F(x['lower_slope']),F(x['upper_slope']),F(x['minimum_peak']),math.inf)
 L.check(x)
 return L

def extension(w,p):
 # A global concave-in-rate extension of any valid linear inverse-demand witness.
 if p==OFF or p==math.inf:return 0
 p=inside(p,0);(l,a),(h,b)=w.p[0],w.p[-1]
 if p<l:
  j,k=w.p[1];return a+(l-p)*(a-k)/(j-l)
 if p<=h:return w(p)
 if b==0:return 0
 j,k=w.p[-2];m=b*(h-j)/(k-b)
 return b*(m/(m+p-h))**2

def fluid(x,curve):
 # For an arbitrary regular curve use concavity in rate and invert the budget by bisection.
 # Numerical oracle only. Class certification below does not discretize this maximization.
 u,v=x['price_interval_cents'];cap=x['inventory'];T=x['horizon_weeks']
 def rate(p):return float(inside(curve(float(p)),0,x['max_rate']))
 if rate(v)*T>=cap:return v*cap
 if rate(u)*T>cap:
  a,b=u,v
  for _ in range(70):
   m=(a+b)/2
   if rate(m)*T>cap:a=m
   else:b=m
  u=b
 def value(p):return p*min(cap,T*rate(p))
 for _ in range(96):
  a=(2*u+v)/3;b=(u+2*v)/3
  if value(a)<value(b):u=a
  else:v=b
 return max(value(u),value(v))

def evaluate(x,policy_factory,curve,seed=777,replicates=128):
 # Trusted externally admissible curve and history policy. Neither class is restricted to a mesh.
 # User supplies a fresh policy per replication, drawn independently of the arrival stream.
 if curve(OFF)!=0:raise ValueError('shutoff')
 L=limits(x)
 jd=fluid(x,curve)
 if jd<=0:raise ValueError('invalid fluid value')
 rng=random.Random(seed);draw=random.Random(seed+1)
 vals=[float(realization(x,policy_factory(L,draw.getrandbits(63)),curve,rng)) for _ in range(replicates)]
 return dict(price_oracle_fluid=jd,replications=replicates,seed=seed,regret_estimate=1-statistics.fmean(vals)/jd,se=statistics.stdev(vals)/math.sqrt(replicates)/jd,scope='Diagnostic evaluation for this curve and policy only')

def A(x,s,lower):
 # Integral expected number of sales E min(Pois(s),x). Outward rounding.
 with localcontext()as c:
  c.prec=58
  r=-D(s.numerator)/D(s.denominator)
  val=F(r.next_plus().exp().next_plus()) if lower else F(r.next_minus().exp().next_minus())
  return x-val*sum((x-i)*s**i/math.factorial(i)for i in range(x))

def certificate(x,plan,n=384):
 L=limits(x);k,u,m=L.lower_slope,L.upper_slope,L.minimum_peak
 l,h=x['price_interval_cents'];C=x['inventory'];M=x['max_rate'];T=x['horizon_weeks']
 assert T==1 and C==5 and l*C>=m and M>=C
 # An admissible hard curve has lambda(h)=C. All full-information sale HJB terms are maximized at h.
 W=Segments(x,L,[(l,C+k*(h-l)),(h,C)])
 assert C>=k*h and W.best(C)==h*C and W(h)==C and W(l)<=M
 lower=1-A(C,F(C),False)/C
 assert plan and all(l<=p<=h and w>0 for p,w in plan) and sum(w for p,w in plan)==1
 assert all(a>=b for (a,_),(b,_)in zip(plan,plan[1:]))
 # For every fluid benchmark quote r and throughput y=min(C,lambda(r)), y>=m/r,
 # lambda(p) >= max(k*(h-p), y + min(k*(r-p),u*(r-p))).
 # On each segment in y the expected markdown revenue is concave, so verify endpoints only.
 best=None;cells=0;worst=None
 for i in range(n):
  a=l+F((h-l)*i,n);b=l+F((h-l)*(i+1),n)
  rows=[(p,w,k*(h-p),min(k*(a-p),u*(a-p)))for p,w in plan]
  knots={m/b,F(C)}
  for _,_,base,inc in rows:
   if m/b<base-inc<C:knots.add(base-inc)
  for y in knots:
   sales=F();income=F()
   for j,(p,w,base,inc)in enumerate(rows):
    sales+=w*max(base,y+inc)
    price_diff=p-(rows[j+1][0]if j+1<len(rows)else 0)
    income+=price_diff*A(C,sales,True)
   test=income/(b*y);cells+=1
   if best is None or test<best:best=test;worst=(a,b,y)
 low=F(math.floor(lower*10**10),10**10)
 up=F(math.ceil((1-best)*10**10),10**10)
 assert 0<low<=up<1
 return dict(lower=low,upper=up,lower_value=float(low),upper_value=float(up),continuous_benchmark_cells=n,checked_knots=cells,limiting_cell=worst,admissible_witness=W.p,method='Arbitrary admissible sellers and nonparametric nature. Lower via one admissible linear hard curve and a known-demand oracle. Upper via a decreasing posted price schedule and monotone intensity coupling over every admissible curve. No equality to measured demand imposed.',optimal=False)


def replay(x,d,folder):
 pr=certificate(x,[(p,F(w))for p,w in d['plan']])
 return dict(value=str(pr['upper']))

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
