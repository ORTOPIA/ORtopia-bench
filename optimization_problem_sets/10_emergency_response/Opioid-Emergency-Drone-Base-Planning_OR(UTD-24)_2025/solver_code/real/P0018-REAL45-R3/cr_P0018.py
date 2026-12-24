from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# Exact integer-fraction branch and bound adapted from P0018/solve.py (the fleet and opening domain have changed).
c=x
n=[i['events'] for i in c['demands']];I=range(len(n));J=range(len(c['sites']));total=sum(n)
v=F(c['speed_m_per_second']);K=v.numerator;H=c['exposure_seconds']*K
base=(c['nonflight_seconds']+(c['takeoffs_per_round_trip']+c['landings_per_round_trip'])*c['seconds_per_takeoff_or_landing'])*K
s=[[base+c['round_trip_factor']*d*v.denominator for d in row] for row in c['distance_metres']]
dom=tuple(tuple(g) for g in c['allowed_sites_zero_based'])
assert total*max(s[i][j] for i in I for j in dom[i])<H*(1-F(c['stability_epsilon']))
travel=[[n[i]*F(d)/v for d in row] for i,row in enumerate(c['distance_metres'])]
@functools.lru_cache(200000)
def station(j,G):
 R=A=B=w=0
 for i in sorted(G):
  r=n[i]*s[i][j];a=r*s[i][j]
  B+=r*(a+2*A);R+=r;A+=a;w+=n[i]
 u=F(A,K*(H-R));z=F(B,K*(4*H*H-R*R))
 return (F(R,H),u,z),w*(u+z)/2,w*z/2
def value(y,k):
 T=sum(travel[i][a] for i,a in enumerate(y))
 data=[station(j,frozenset(i for i,a in enumerate(y) if a==j)) for j in J]
 W=sum(data[j][k[j]] for j in J if k[j])
 return (T+W, T, W,[x[0] for x in data])

avail=[]
assert c['stability_epsilon']=='0'
max_duration=max(s[i][j] for i in I for j in dom[i])
assert F(total*max_duration**2,K*(H-total*max_duration))<c['upper_U_seconds']
for size in range((c['fleet']+1)//2,c['max_open']+1):
 for open_set in combinations(J,size):
  domain=tuple(tuple(j for j in g if j in open_set)for g in dom)
  if not all(domain):continue
  nearest=tuple(min(domain[i],key=lambda a:travel[i][a]) for i in I)
  lb=sum(travel[i][a]for i,a in enumerate(nearest))
  avail.append((lb,domain,nearest,open_set))
avail.sort()
def options(S):
 for extras in combinations(S,c['fleet']-len(S)):
  yield tuple(int(j in S)+int(j in extras) for j in J)
best,policy=min((value(nearest,k)[0],(nearest,k))for k in options(avail[0][3]) for nearest in [avail[0][2]])
stats=[]
def emit(proven):
 y,k=policy
 z,t,u,us=value(y,k);assert z==best
 assert sum(k)==13 and sum(bool(v) for v in k)<=8 and all(k[a] and a in dom[i]for i,a in enumerate(y))
 save('min',z/total,dict(assignment_zero_based=y,drones=k,station_load_U1_U2=[[str(t0)for t0 in line]for line in us]),(best if proven else avail[0][0])/total,proven,'Exact rational increasing-marginal queue-cost branch and bound over all feasible station counts',dict(exact=str(z/total),coverage_sets=len(avail),searched=len(stats),nodes=sum(a['nodes']for a in stats)))
emit(False)
def search(dom,k,st):
 global best,policy
 st['nodes']+=1
 while True:
  fixed=[frozenset(i for i in I if dom[i]==(j,)) for j in J]
  possible=[frozenset(i for i in I if j in dom[i]) for j in J]
  def w(j,G):return (station(j,G)[k[j]] if k[j] else 0)
  lb=sum(w(j,fixed[j])+sum(travel[i][j] for i in fixed[j]) for j in J)
  new=list(dom);live=[]
  for i,d in enumerate(dom):
   if len(d)<2:continue
   live.append(i)
   low={j:travel[i][j]+w(j,fixed[j]|{i})-w(j,fixed[j]) for j in d}
   top=min(travel[i][j]+w(j,possible[j])-w(j,possible[j]-{i}) for j in d)
   new[i]=tuple(a for a in d if low[a]<=top)
   assert new[i]
   lb+=min(low.values())
  if lb>=best:
   st['bound_prunes']+=1;return
  if tuple(new)==dom:break
  st['dominance_deleted']+=sum(map(len,dom))-sum(map(len,new))
  dom=tuple(new)
 if not live:
  y=tuple(d[0] for d in dom);assert value(y,k)[0]==lb
  best=lb;policy=(y,k);return
 i=max(live,key=lambda i:n[i])
 for j in sorted(dom[i],key=lambda a:travel[i][a]):
  search(dom[:i]+((j,),)+dom[i+1:],k,st)

for lb,d0,nearest,S in avail:
 if lb>=best:break
 for k in options(S):
  st=dict(drones=k,nodes=0,dominance_deleted=0,bound_prunes=0)
  search(d0,k,st);stats.append(st)
 emit(False)
emit(True)
