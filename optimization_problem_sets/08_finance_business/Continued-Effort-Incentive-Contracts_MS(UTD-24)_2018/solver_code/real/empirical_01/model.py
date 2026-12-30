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
PID='P0513'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need
def refuse(call):
 try:call()
 except (ValueError,AssertionError,KeyError,TypeError,IndexError): return True
 raise RuntimeError('rejected-case test failed')



import random

import numpy as np

from scipy.integrate import quad

def v(x):return float(Q(str(x)))

def data(x):return {k:v(a)for k,a in x.items() if type(a)in(int,float) or k in ('r','rho','R','c','mu','mu_low')}

def local(n,x,s,w,control):
 # state is 1 for operating, up, or in collaboration. 0 means down or suspended.
 # control = (flow, conditional event promise before cash, event cash,
 #            probability of exit on machine jump / switching intensity,
 #            switch promise before cash, switch cash, change mode upon arrival)
 l,y,I,q,z,J,toggle=control
 require(all(math.isfinite(t)and t>=0 for t in (w,l,y,I,q,z,J))and I<=y and J<=z and s in (0,1)and toggle in (0,1),'cash or participation')
 r=x['r'];delta=y-w
 if n==511:
  require(q<=1 and z==J==toggle==0,'exit probability')
  key='up_to_down_' if s else 'down_to_up_'
  mu=x[key+'effort'];other=x[key+'shirk'];cost=x['c_up']if s else x['c_down']
  h=(1-q)*y-w
  require((mu-other)*h>=cost-1e-11,'machine effort')
  return r*w-l-mu*h,mu,0,s*x['R']-cost-l
 if n==512:
  b=x['effort_cost'];mu=x['mu']if s else x['base_rate']
  require(max(w,y-I,z-J)<=x['W_cap'] and l>=s*b,'cap or reimbursement')
  require(not s or (mu-x['base_rate'])*delta>=b-1e-10,'production effort')
  return x['rho']*w+s*b-l-mu*delta-q*(z-w),mu,q,-l-s*(x['work_cost']-b)
 require(n==513 and s and q==z==J==0,'arrival-only contract')
 require((x['mu']-x['mu_low'])*delta>=x['c']-1e-11,'continued effort')
 if toggle:require(I==y,'exit payment')
 return x['rho']*w+x['c']-l-x['mu']*delta,x['mu'],0.,-l

def solve(x):
 x=data(x);m=x['mu'];m0=x['mu_low'];r=x['r'];R=x['R'];b=x['c'];beta=b/(m-m0)
 assert r==x['rho']and 0<m0<m and beta<R
 cap=(m*beta-b)/r
 # Theorem 1 for equal discounting includes every IC contract.
 # This implements the theorem's entire one-dimensional initial domain.
 def score(w,dt):
  require(0<w<=cap and dt>=0,'score')
  lifetime=math.log(cap/(cap-w))/r if w<cap else math.inf
  if dt>=lifetime:return (0,0,lifetime)
  a=w+(w-cap)*math.expm1(r*dt) if w<cap else cap
  cash=max(0,a+beta-cap);choice=(0,a+beta,cash,0,0,0,0)
  drift=local(513,x,1,a,choice)[0]
  assert abs(drift-r*(a-cap))<1e-8
  return min(a+beta,cap),cash,dt
 for z in [1e-5,1.,cap/2,cap-.1,cap]:
  for dt in [0,.01,1.,1e3]:score(z,dt)
 refuse(lambda:local(513,x,1,1,(0,1,0,0,0,0,0)))
 assert score(1,1e3)[0]==0 and score(cap,1e3)[0]==cap
 # Elementary global upper and independent risk-process lower for this witness.
 surplus=(m*R-b)/r;outside=m0*R/r
 from scipy.optimize import brentq
 root=brentq(lambda t:r*cap*t+m*math.expm1(-t*beta),1e-5,2*m/(r*cap))
 t=.99999*root;assert r*cap*t+m*math.expm1(-t*beta)<0
 w=math.log((surplus-outside)*t)/t
 assert 0<w<cap
 lower=surplus-(surplus-outside)*math.exp(-t*w)-w

 return dict(score=w,theta=t,cap=cap),lower,surplus
def replay(x,d):
 s,a,b=solve(x)
 assert set(d)==set(s) and all(math.isclose(d[k],v,rel_tol=1e-12)for k,v in s.items())
 return dict(value=None,lower=a,upper=b)
if __name__=='__main__':print(solve(rd(INPUT)))
