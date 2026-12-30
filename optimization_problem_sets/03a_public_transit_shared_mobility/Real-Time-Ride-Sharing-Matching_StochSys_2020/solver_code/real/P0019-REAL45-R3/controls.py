from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0019-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0019-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0019'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from fractions import Fraction as Q
require=need


from itertools import accumulate

import random,bisect,base64

from collections import Counter

def ride(x,policy,seed):
 # One arrival and one potential-abandonment clock per type. Exogenous
 # increments are independent across types. No sampling of a rejected
 # request is skipped, even if no driver was available.
 I=x['driver_types'];J=x['rider_types'];q=x['initial_idle_by_type'][:]
 h=list(map(lambda a:float(Q(a)),x['exit_hazard_per_driver_hour']))
 streams=[random.Random(f'{seed}/clock/{i}')for i in range(2*I+J)]
 rnd=random.Random(f'{seed}/patience')
 coins=random.Random(f'{seed}/policy')
 clocks=[r.expovariate(1.)for r in streams]
 past=[];D=[[0]*J for _ in range(I)];count=[0]*J
 periods=list(map(lambda a:float(Q(a)),x['period_hours']))
 def mark(j,m):
  F=list(accumulate(float(Q(z))for z in x['patience_probabilities'][m][j]))
  return x['patience_units'][bisect.bisect_right(F[:-1],rnd.random())]
 time=0
 for m,span in enumerate(periods):
  rates=list(map(lambda a:float(Q(a)),x['new_driver_rate_per_hour'][m]))+[0]*I+list(map(lambda a:float(Q(a)),x['rider_rate_per_hour'][m]))
  stop=time+span
  while time<stop:
   rates[I:2*I]=[a*b for a,b in zip(q,h)]
   dt,k=min((clocks[i]/u,i)for i,u in enumerate(rates)if u>0) if any(rates)else (math.inf,0)
   for i,u in enumerate(rates):clocks[i]=max(0.,clocks[i]-min(dt,stop-time)*u)
   if dt>=stop-time:time=stop;break
   time+=dt;clocks[k]=streams[k].expovariate(1.)
   if k<I:
    q[k]+=1;past.append(('supply',time,k+1))
   elif k<2*I:
    q[k-I]-=1;past.append(('exit',time,k-I+1))
   else:
    j=k-2*I;count[j]+=1
    a=policy(time,m,j+1,count[j],tuple(q),tuple(past),coins.random())
    require(type(a)is int and 0<=a<=I and (not a or q[a-1]>0),'invalid or empty recommendation')
    marks=tuple(mark(j,l)for l in range(len(periods)))
    accepted=bool(a and marks[m]>=x['pickup_time_units'][a-1][j])
    if accepted:q[a-1]-=1;D[a-1][j]+=1
    past.append(('passenger',time,j+1,a,accepted,marks))
   require(min(q)>=0,'negative inventory')
 return dict(omega=seed,served=D,score=sum(D[i][j]*x['match_reward'][i][j] for i in range(I)for j in range(J)),events=len(past))
