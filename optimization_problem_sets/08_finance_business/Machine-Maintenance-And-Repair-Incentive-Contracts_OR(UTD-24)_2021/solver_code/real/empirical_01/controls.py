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
PID='P0511'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need


import random

import numpy as np

from scipy.integrate import quad

def v(x):return float(Q(str(x)))

def data(x):return {k:v(a)for k,a in x.items() if type(a)in(int,float) or k in ('r','rho','R','c','mu','mu_low')}

def out511(x,s):
 u,d=x['up_to_down_shirk'],x['down_to_up_shirk'];r=x['r']
 return x['R']/r*(d+r*s)/(r+d+u)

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

def impulse(n,x,s,w,cash,switch):
 require(0<=cash<=w and switch in (0,1),'impulse')
 stop=switch and n!=512
 require(not stop or cash==w,'terminal promise')
 final=0.
 if stop:final=out511(x,s)if n==511 else x['mu_low']*x['R']/x['r']
 if switch and n==512 and s==0:final-=x['start_cost']
 return (None if stop else s^switch),w-cash,final-cash

def trajectory(n,x,s,w,policy,until,seed):
 # A predictable rule of public history chooses controls and the next review
 # (with optional deterministic switch or cash if no event occurs before it).
 rng=random.Random(seed);r=x['r'];t=0.;H=[];profit=-x['start_cost']*s if n==512 else 0.
 while t<until-1e-12:
  con,review,cash,flip=policy(t,s,w,tuple(H))
  drift,mu,intensity,flow=local(n,x,s,w,con)
  l,y,I,q,z,J,toggle=con;wait=rng.expovariate(mu+intensity)
  require(review>0,'review')
  dt=min(until-t,review,wait)
  profit+=math.exp(-r*t)*flow*(-math.expm1(-r*dt))/r;t+=dt
  w+=drift*dt;require(w>=-1e-8 and (n!=512 or w<=x['W_cap']+1e-8),'continuation')
  if t>=until:break
  if dt==review:
   kind='review';s,w,amount=impulse(n,x,s,w,cash,flip)
  elif rng.random()*(mu+intensity)<mu:
   kind='arrival'
   if n==511:
    s=1-s
    if rng.random()<q:amount=out511(x,s);s=None;w=0
    else:amount=-I;w=y-I
   else:
    amount=(x['event_reward'] if n==512 else x['R'])-I;w=y-I
    if toggle:
     s,w,adjust=impulse(n,x,s,w,0,1);amount+=adjust
  else:
   kind='random switch';amount=-J-(1-s)*x['start_cost'];s=1-s;w=z-J
  profit+=math.exp(-r*t)*amount;H.append((t,kind,s,w,amount))
  if s is None:break
 return dict(value_until_stop_or_cut=profit,events=len(H),end=s,switches=sum(a[1]=='random switch' for a in H))
