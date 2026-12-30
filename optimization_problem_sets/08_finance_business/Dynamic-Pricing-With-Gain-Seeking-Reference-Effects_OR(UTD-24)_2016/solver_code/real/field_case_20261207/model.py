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
RESULT=ANSWER/'bounds.json'
PID='P0499'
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
def pricing499(x,policy,n):
 a=F(x['base_slope']);r=F(x['reference_price_cents'],100);U=F(x['price_cap_ratio'])*r
 b=F(x['reference_units'],x['reference_weeks'])+a*r
 al,g=F(x['memory']),F(x['discount']);gain=a*F(x['gain_slope_relative']);loss=a*F(x['loss_slope_relative'])
 assert 0<g<1 and b>=(a+loss)*U
 r=float(r);u=float(U);lo=0.;g0=float(g);a,b,gain,loss,al=map(float,[a,b,gain,loss,al]);weight=1.
 for i in range(n):
  q=float(policy(i,r))
  if not math.isfinite(q) or q<0 or q>u:raise ValueError('price')
  lo+=weight*q*(b-a*q+(gain if r>q else loss)*(r-q))
  weight*=g0;r=al*r+(1-al)*q
 return lo,lo+weight*u*(b+gain*u)/(1-g0)

def audit499():
 d,x,s=source(499);folder=FOLDER
 # Recheck every rational Bellman branch over [0,U], over the entire horizon.
 pr=rd(folder/'all_prices_policy.json');n=len(pr['slopes'])
 r=F(x['reference_price_cents'],100);a=F(x['base_slope']);u=r*F(x['price_cap_ratio'])
 al=F(x['memory']);b=F(x['reference_units'],x['reference_weeks'])+a*r;g=F(x['discount']);e1=a*F(x['gain_slope_relative']);e2=a*F(x['loss_slope_relative'])
 c=list(map(F,pr['slopes']));step=u/n;H=[F(0)];ad=[];delta=F(pr['delta_upper']);low=F(pr['delta_lower']);assert c==sorted(c)
 for v in c:H.append(H[-1]+step*v)
 for i in range(n+1):
  q,j,e=pr['controls'][i];q,e=F(q),F(e);assert e in [e1,e2] and 0<=q<=u
  base=F(0)
  for k in range(n):
   for effect in [e1,e2]:
    A=a+effect;B=b+effect*i*step+g*(1-al)*c[k];C=H[i]+delta-g*(H[k]+c[k]*(al*i*step-k*step))
    assert C>=0 and C-u*B+A*u**2>=0 and (not 0<B<2*u*A or 4*A*C>=B**2)
  ad.append((q,e*q+g*al*c[j],q*(b-a*q+e*(step*i-q))+g*(H[j]+c[j]*(al*step*i+(1-al)*q-step*j))-H[i]))
 for i in range(n):
  q,l0,h0=ad[i];q1,l1,h1=ad[i+1]
  def support(t):return max(h0+(l0-c[i])*t,h1+(l1-c[i])*(t-step))
  cross=(h0-h1+(l1-c[i])*step)/(l1-l0) if l0!=l1 else step
  assert min(support(t)for t in (0,step,max(F(0),min(step,cross))))>=low
 val=max(H[j]+slope*(r-step*j) for j,slope in enumerate(c))
 lb=val+low/(1-g);ub=val+delta/(1-g)
 assert lb==F(pr['lower']) and ub==F(pr['upper']) and (ub-lb)*100<lb
 controls=list(map(lambda z:tuple(map(float,z)),ad));ds=float(step)
 def full(t,v):
  i=min(n-1,max(0,int(v/ds)));q,l0,h0=controls[i];q1,l1,h1=controls[i+1];s=v-i*ds
  return q if h0+(l0-float(c[i]))*s>=h1+(l1-float(c[i]))*(s-ds)else q1
 for p in [lambda i,r:-1,lambda i,r:float('nan')]:must_fail(lambda:pricing499(x,p,1))
 sample=pricing499(x,full,32000);other=pricing499(x,lambda i,r:1+math.sin(i)**2,1000)

 return dict(value=None,lower=str(lb),upper=str(ub))
def replay(x,d,folder):
 global FOLDER
 FOLDER=folder
 assert d['controller']=='all_prices_policy.json' and sha(folder/d['controller'])==d['sha256']
 return audit499()

if __name__=='__main__':print(replay(rd(INPUT),rd(RESULT)['decisions'],ANSWER))
