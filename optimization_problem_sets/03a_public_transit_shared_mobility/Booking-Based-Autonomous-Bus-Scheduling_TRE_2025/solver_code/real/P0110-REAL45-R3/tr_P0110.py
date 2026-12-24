"""Transport-specific solvers for the REAL45 experimental batch."""
from api import *
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
from math import inf,sqrt,ceil,floor,hypot,isfinite
from fractions import Fraction as F
from copy import deepcopy
from pathlib import Path
import random,time,math,json
import gurobipy as gp
from gurobipy import GRB as G,quicksum as qs
def model():
 m=gp.Model(PID)
 m.Params.Threads=1
 m.Params.NodefileStart=.15
 m.Params.NodefileDir=str(OUT)
 m.Params.MIPGap=0
 m.Params.MIPGapAbs=0
 m.Params.Seed=int(PID[1:])
 m.Params.DisplayInterval=30
 m.Params.FeasibilityTol=1e-8
 m.Params.IntFeasTol=1e-8
 return m
def solve(m,cb=None,secs=None):
 if left()<3:return
 m.Params.TimeLimit=max(.05,min(left()-2.,secs or left()))
 m.optimize(cb)

from functools import lru_cache
import heapq,bisect
s=x['completed_operating_data'];P=s['passengers'];R=x['route_parameters']['stops'];O=x['operational_parameters']
assert O['total_number_of_trips_n']==36 and O['vehicle_load_capacity_threshold_pax']==10 and s['objective_normalization']==[1053,210,35]
U=600
visit=[0,1,2,3,4,4,3,2,1,0]
T=[round(U*r['running_time_to_next_min'])for r in R[:-1]]
hop=[0]+T+[600]+T[::-1]
r=[round(U*a['arrival_min'])for a in P];d=[a['destination']for a in P]
a,b,c=[[i for _,i in sorted((r[j],j)for j,p in enumerate(P) if (p['origin'],p['booked'])==typ)]for typ in [(0,True),(0,False),(1,True)]]
assert len(a)+len(b)+len(c)==len(P)==351
e1=hop[1]+300;last=351
assert all((r[i]-e1)%U>60 for i in c)
av=[tuple(bisect.bisect_right([r[i]for i in block],t*U+offset) for block,offset in [(a,0),(b,0),(c,e1)])for t in range(last+1)]
mult=math.lcm(2*1053*600,700,175)
wait=mult//(2*1053*600);pen=mult//700;link=mult//175
# Times are integer ticks of 1/600 minute. Boarding is deterministic: the second origin has no arrivals in its dwell ambiguity interval.
@lru_cache(None)
def step(t,A,B,C):
 aa,bb,cc=av[t];i=min(A+10,aa);j=min(B+10+A-i,bb);ps=a[A:i]+b[B:j]
 drop=sum(d[z]==1 for z in ps);k=min(C+10-len(ps)+drop,cc)
 tm=t*U+e1+max(6*drop,5*(k-C));ids=c[C:k]
 val=sum(t*U-r[z] for z in ps)+sum(tm-r[z]for z in ids)
 return i,j,k,val*wait
def replay(path,lb,done=False):
 unused=set(range(len(P)));prev=[];end={};tr=[];w=0
 for j,t in enumerate(path):
  stops=[];on=[];t0=t*U
  pred=next((l for l,(u,v,_)in end.items()if 1800<=t0-u<=4800 and v<=t0),None)
  veh=end.pop(pred)[2]if pred is not None else len(end)
  for k,y in enumerate(visit):
   tm=t0 if k==0 else dep+hop[k]
   out=[z for z in on if d[z]==y];on=[z for z in on if z not in out]
   def pick(when):return sorted((i for i in unused if k<5 and P[i]['origin']==y and r[i]<=when),key=lambda i:(not P[i]['booked'],r[i],i))[:10-len(on)]
   boarding=pick(tm+(300 if k else 0));dur=300+max(5*len(boarding),6*len(out))
   if k==0:tm-=dur
   dep=tm+dur
   assert pick(dep)==boarding and tm>=0 and (not prev or tm-prev[k]>=3600)
   on+=boarding;unused.difference_update(boarding);w+=sum(dep-r[z]for z in boarding)
   stops.append(dict(visit=k,stop=y,arrival=tm/U,departure=dep/U,dwell=dur/U,boarding=boarding,alighting=out,n_boarding=len(boarding),n_alighting=len(out),load=len(on)))
  prev=[round(z['departure']*U)for z in stops];end[j]=(tm,dep,veh)
  assert len(end)<=4 and dep<=380*U and not on
  tr.append(dict(trip=j,vehicle=veh,departure=t,predecessor=pred,stops=stops))
 assert not unused
 score=w*wait+pen*(path[-1]-path[0]-6*35)-link*(36-len(end))
 save('min',score/mult,dict(trips=tr),lb/mult,done,'Integer-tick queue and vehicle endpoint dynamic program with admissible waiting bound',dict(scale=mult,score=score,links=36-len(end),total_wait_minutes=w/U))
 return score
path=tuple(12+35*(i//4)+[0,9,18,27][i%4]for i in range(36))
best=replay(path,-35*link)
arrival=sorted(r[i]for i in a+b);pre=[0]
for q in arrival:pre.append(pre[-1]+q)
sys.setrecursionlimit(10000)
# Exact relaxation at origin zero retaining headway and passengers, ignoring vehicle restrictions.
@lru_cache(None)
def relax(k,q,t):
 if k==0:return 0 if q==333 else 10**16
 if t>last-7*(k-1)or 333-q>10*k:return 10**16
 z=min(q+10,av[t][0]+av[t][1])
 return min(relax(k,q,t+1)+pen,relax(k-1,z,t+7)+pen+wait*((z-q)*t*U-pre[z]+pre[q]))
rest=[sum((e1-r[i])%U for i in c[k:])*wait for k in range(len(c)+1)]
def estimate(k,t,u,v,z,num):
 return relax(k,u+v,t+7)+rest[z]-min(k,32-num)*link
# All headways >=7 suffice for every visit since incremental dwell is <=0.22 min. Last arrival is 27.73..27.96 min after departure: integer connection differences exactly 31..35. A predecessor can serve at most one future departure.
assert 27*U<sum(hop)+8*300 and sum(hop)+8*300+120<28*U
def search():
 global best,path
 front=[];dist={}
 for t in range(1,last-7*35+1):
  i,j,l,val=step(t,0,0,0);z=val+estimate(35,t,i,j,l,0)
  if z<best:heapq.heappush(front,(z,val,(t,),i,j,l,(t,)))
 it=0;lo=0
 while front:
  z,val,h,i,j,l,seq=heapq.heappop(front);k=36-len(seq);t=h[-1]
  if z>=best:break
  if left()<9:
   replay(path,z);return
  if k==0:
   if i+j+l==351:
    assert replay(seq,z)==val;path=seq;best=val;break
   continue
  key=(k,h,i,j,l)
  if dist.get(key,inf)<=val:continue
  dist[key]=val;it+=1
  if it%100000==0:print('searched',it,'queue',len(front),z/mult,best/mult,flush=True)
  # Earliest possible final completion using available tails.
  if len(h)==4 and sum(max(0,(last-r0)//31) for r0 in h)<k:continue
  for u in range(t+7,min(last-7*(k-1),t+35 if len(h)==4 else last)+1):
   old=next((p for p in h if 31<=u-p<=35),None)
   if old is None and len(h)==4:continue
   hh=tuple(p for p in h if p!=old)+(u,);ii,jj,ll,f=step(u,i,j,l)
   vv=val+f+pen*(u-t-6)-link*(old is not None)
   zz=vv+estimate(k-1,u,ii,jj,ll,37-k-len(hh))
   if zz>=best or (k==1 and ii+jj+ll<351):continue
   if k==1:
    path=seq+(u,);best=vv;assert replay(path,z)==best
   else:heapq.heappush(front,(zz,vv,hh,ii,jj,ll,seq+(u,)))
 print('expanded',it,'relax',relax.cache_info(),flush=True)
 replay(path,best,True)
search()

