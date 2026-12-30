from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'III-03'
ANSWER=PROJECT/'solutions'/'real'/'III-03'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0527'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need
from functools import lru_cache


import random,statistics

from bisect import bisect_left

def route(x,seed,policy,keep=8192,warmup=1024):
 rng=random.Random(seed);g=x['geometry'];factor=g['sphere_radius_km']/x['travel_km_per_hour']
 a=factor*math.radians(g['east']-g['west'])*math.cos(math.radians((g['north']+g['south'])/2))/2
 b=factor*math.radians(g['north']-g['south'])/2
 timing=[val(x['hours_per_job_setup'])+int(k)*val(x['hours_per_pothole'])for k,n in x['potholes_per_order_histogram'].items()for _ in range(n)]
 lam=val(x['arrivals_per_hour']);queue={};pos=(0.,0.);t=0.;i=0;answers={};nxt=rng.expovariate(lam);reroutes=0;history=[]
 def arrive():
  nonlocal i,nxt
  queue[i]=(nxt,(rng.uniform(-a,a),rng.uniform(-b,b)),rng.choice(timing));history.append(('arrive',i,queue[i]));i+=1;nxt+=rng.expovariate(lam)
 while len(answers)<keep:
  while nxt<=t:arrive()
  key,location,review=policy(t,pos,queue.copy(),(a,b),history)
  require(key is None or key in queue,'unknown job')
  dest=location if key is None else queue[key][1]
  require(len(dest)==2 and abs(dest[0])<=a and abs(dest[1])<=b and review>0,'standby')
  dist=math.dist(pos,dest);end=t+dist
  if dist==0 and key is None:end=math.inf
  action_time=min(nxt,t+review)
  if end>action_time:
   if dist:pos=tuple(p+(d-p)*(action_time-t)/dist for p,d in zip(pos,dest))
   t=action_time;continue
  if key is not None:
   reroutes+=int(key!=min(queue));start,_,dur=queue.pop(key);t=end+dur
   if warmup<=key<warmup+keep:answers[key]=t-start
   history.append(('complete',key,t))
  else:t=end
  pos=dest
 return statistics.mean(answers.values()),reroutes
