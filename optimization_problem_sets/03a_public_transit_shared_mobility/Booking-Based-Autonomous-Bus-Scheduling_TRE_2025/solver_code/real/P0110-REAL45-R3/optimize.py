from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0110-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0110-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0110'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import collections,functools,bisect
x=rd(INPUT);Q=x['completed_operating_data']['passengers']
check=dict(value=float(rd(RESULT)['benchmark']['feasible_value']))
arr=[sorted(round(300*q['arrival_min']) for q in Q if q['origin']==i) for i in range(2)]
A,B=arr;assert all(abs(round(300*q['arrival_min'])-300*q['arrival_min'])<1e-7 for q in Q)
assert len(A)==333 and len(B)==18
assert all(v%300==180 for v in B)
# Departure gaps >=7, possible same-vehicle gaps 31..35; last departure <=351.
# A trip departs origin and reaches final station after 22 11/15 + 1 + 4 + [0,.2] min.
# At j=1 all arrivals have fraction .6 so eligibility is identical for every permitted dwell.
scale=4422600;assert scale//(2106*300)==7 and scale//700==6318 and scale//175==25272
CA=[0]
for a in A:CA.append(CA[-1]+a)
NB=[bisect.bisect_right(B,d*300+1850) for d in range(352)]
NA=[bisect.bisect_right(A,d*300) for d in range(352)]
def step(d,prev,q):
 v=min(q+10,NA[d]);w=(v-q)*d*300-(CA[v]-CA[q])
 for i in range(NB[prev],NB[d]):w+=max(0,d*300+1820-B[i])
 return v,7*w+(6318*(d-prev-6) if prev else 0)
BIG=10**10
@functools.lru_cache(None)
def lower(n,prev,q):
 if n==0:return 0 if q==333 and NB[prev]==18 else BIG
 if q+n*10<333:return BIG
 best=BIG
 for d in range(prev+7 if prev else 1,352-7*(n-1)):
  v,c=step(d,prev,q)
  if c<best:best=min(best,c+lower(n-1,d,v))
 return best
# Exact cost at 1/600 minute resolution. All walk-ups from origin 0 alight at 1,
# all booked parties from 0 alight at 2 or later.
assert all((q['booked'] and q['destination']>1) or (not q['booked'] and q['destination']==1) for q in Q if not q['origin'])
assert all(q['booked'] for q in Q if q['origin']==1)
origin_lists=[sorted(round(q['arrival_min']*600) for q in Q if q['origin']==0 and q['booked']==b) for b in [True,False]]
counts0=[[bisect.bisect_right(v,d*600) for d in range(352)] for v in origin_lists]
pref=[[0]+list(__import__('itertools').accumulate(v)) for v in origin_lists]
def exact(d,prev,done):
 i,j,k=done;u=min(10,counts0[0][d]-i);w=min(10-u,counts0[1][d]-j)
 b=min(10-u,NB[d]-k)
 t1=d*600+3640+max(5*b,6*w)
 cost=(u+w)*d*600-pref[0][i+u]+pref[0][i]-pref[1][j+w]+pref[1][j]+sum(t1-2*B[q] for q in range(k,k+b))
 return (i+u,j+w,k+b),7*cost+(12636*(d-prev-6) if prev else 0)
scale*=2
cut=math.ceil(check['value']*scale)+2
states={((),0,(0,0,0)):0}
counts=[]
for trip in range(36):
 left=35-trip;nexts={}
 for (tails,used,q),cost in states.items():
  prev=tails[-1] if tails else 0
  for d in range(prev+7 if prev else 1,min(351-7*left,tails[-1]+35 if used==4 else 351)+1):
   link=any(31<=d-t<=35 for t in tails)
   k=used+1-int(link)
   if k>4:continue
   v,c=exact(d,prev,q);z=cost+c
   threshold=cut+(36-k)*50544
   if z>=threshold or z+2*lower(left,d,v[0]+v[1])>=threshold:continue
   # Any old tail at least 29 min ago expires before the next possible departure.
   new=tuple(t for t in tails if d-t<29)+(d,)
   key=new,k,v
   if z<nexts.get(key,BIG):nexts[key]=z
 states=nexts;counts.append(len(states))
 assert states,(trip,counts)
 if trip%8==0:print('states',trip,len(states),flush=True)
value=min(c-(36-used)*50544 for (_,used,done),c in states.items() if done==(len(origin_lists[0]),len(origin_lists[1]),18))
assert abs(value/scale-check['value'])<1e-8
lb=float(F(value,scale))-1e-8
assert lb<=check['value']
print(F(value,scale))
