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
PID='P0505'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need
from functools import lru_cache


import random,statistics

from bisect import bisect_left

def val(z):return float(Q(z))

def sample(v):return dict(n=len(v),mean=statistics.mean(v),se=statistics.stdev(v)/math.sqrt(len(v)))

class Tape:
 def __init__(self,laws,seed):
  self.v=[[]for r in laws];self.rng=[random.Random(str((seed,j)))for j in range(len(laws))]
  self.laws=laws
 def __call__(self,j,n):
  a=self.v[j];law=self.laws[j]
  while len(a)<=n:
   p=self.rng[j].random()
   for t,q in law:
    p-=q
    if p<=0:break
   a.append(t)
  return a[n]

def capacity(e,acts,dt):
 require(len(e)==len(acts) and all(math.isfinite(u) and u>=0 for u in e) and dt>0,'efforts')
 for k in (0,1):require(sum(v for v,(i,l)in zip(e,acts)if k==l)<=dt+1e-11,'overloaded')

def renewal(law,acts,discount,h,seed,policy,T,network=False):
 # Each decision sets cumulative effort until a review or the next observed jump.
 # A callable segment may vary continuously. Constant rates have an exact fast path.
 from scipy.optimize import brentq
 tape=Tape(law,seed);count=[0]*len(law);left=[tape(j,0)for j in range(len(law))]
 q=[0,0];t=value=0.;history=[];effort=[0.]*len(acts)
 while t<T-1e-9:
  obs=(t,tuple(q),tuple(count),tuple(effort))
  rates,review=policy(obs,tuple(history),tape if network else None)
  dt=min(review,T-t,*left[:2])
  if callable(rates):
   # The callable's specification is a continuous feasible cumulative effort curve.
   last=[0.]*len(acts)
   for k in range(1,9):
    y=rates(dt*k/8);capacity([a-b for a,b in zip(y,last)],acts,dt/8);last=y
   for j in range(len(acts)):
    if rates(dt)[j]>=left[j+2]:
     dt=brentq(lambda u:rates(u)[j]-left[j+2],0,dt)
   inc=rates(dt)
  else:
   capacity(rates,acts,1)
   for j,r in enumerate(rates):
    if r>0:dt=min(dt,left[j+2]/r)
   inc=[r*dt for r in rates]
  capacity(inc,acts,dt)
  if network:
   for i in (0,1):require(sum(z for z,(a,k)in zip(inc,acts)if i==a)<=q[i]*dt+1e-10,'job availability')
  value+=sum(a*b for a,b in zip(h,q))*math.exp(-discount*t)*(-math.expm1(-discount*dt))/discount
  t+=dt;history.append((obs,tuple(inc),t))
  for j,y in enumerate([dt,dt]+list(inc)):
   left[j]-=y
   if j>=2:effort[j-2]+=y
   if left[j]<1e-9:
    require(left[j]>=-1e-8,'overservice')
    count[j]+=1;left[j]=tape(j,count[j])
    if j<2:q[j]+=1
    else:q[acts[j-2][0]]-=1
  require(min(q)>=0,'negative population')
  for i in (0,1):assert q[i]==count[i]-sum(count[j+2]for j,(a,k)in enumerate(acts)if i==a)
 return value
