from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0465-MarkVend-Analytic-Feedback'
ANSWER=PROJECT/'solutions'/'real'/'P0465-MarkVend-Analytic-Feedback'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0465'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import random,statistics
from collections import Counter,defaultdict
def num(x):
 if isinstance(x,F):return x
 if type(x)not in (str,int,float):raise ValueError('scalar')
 return F(str(x))

def inside(x,l,r=None):
 v=num(x)
 if v<l or (r is not None and v>r):raise ValueError('action outside original domain')
 return v

def inventory465(x,env,policy,rng):
 A,B,noise=env;state=F(x['initial']);history=[];total=0
 for t in range(1,x['T']+1):
  p,y=policy(t,state,tuple(history));p=inside(p,0,1);y=inside(y,state)
  lo,hi=rng.choice(noise);d=A+B*p+lo+(hi-lo)*F(rng.getrandbits(53),2**53)
  assert d>0
  residual=y-d
  total+=x['price_scale']*p*d-x['setup']*(y>state)-x['unit_cost']*(y-state)-x['hold']*max(0,residual)-x['backlog']*max(0,-residual)
  state=residual;history.append((y,p,d))
 return total/x['T']
