"""Independent certificate for the optional-stop model.
Terminal groups arrive 1..3 minutes late relative to the unshifted train.
A train serving station u cannot depart earlier than 2(u-1) minutes before
its clock there. Therefore a non-nominal group can be charged the smaller
of a 1-module trip and the minimum waiting until a later train could leave.
On a DRT trip all groups except its latest group already waited longer than
this price. Extra rail modules are charged only for nominal passengers, from
the crossing of each capacity threshold to the terminal. Enumerate the
48 shift/stop combinations per cohort, ignoring downstream stops, inventory
and headway for this lower bound. The matching schedule checks all three.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json,hashlib
from pathlib import Path
import math
def verify(d):
 assert d['stations']==22 and d['capacity']==20 and d['max_formation']==2 and d['running_time']==5
 assert d['dwells']==[2,2,2] and d['shift_bounds']==[[0,5]]*3 and d['baseline_arrivals']==[1,25,49]
 assert (d['value_time'],d['zeta_pa'],d['zeta_op'],d['wait_weight'],d['ride_weight'])==(.25,.5,1.,2,1)
 sc=d['scenarios'];W=[F(str(s['probability']))for s in sc];assert min(W)>0
 cohorts=[]
 for s in sc:
  m={}
  for p in s['passengers']:
   u=p['origin'];i,l=divmod(p['arrival']-3-7*u,24)
   assert p['destination']==21 and i in (0,1)and 1<=u<=3 and 1<=l<=3 and (i,u)not in m
   m[i,u]=(l,p['size'])
  assert len(m)==6
  cohorts.append(m)
 def cost(i,shift,mask,m):
  score=10**9
  for bits in range(8):
   count=fee=0
   for u in (1,2,3):
    l,n=m[i,u];dist=21-u;fee+=5*dist*n
    if bits>>(u-1)&1:
     lag=shift-2*(u-(mask&((1<<u)-1)).bit_count())
     if not mask>>(u-1)&1 or lag<l:break
     if count<=20<count+n:fee+=14*dist
     count+=n
     if count>40:break
     fee+=2*n*(lag-l+(mask>>u).bit_count())
    else:fee+=min(36*dist,2*n*(24-2*(u-1)-l))
   else:score=min(score,fee)
  return score
 best=[];lb=3*756*sum(W)
 for i in range(2):
  v,h,M=min((sum(w*cost(i,h,M,m)for w,m in zip(W,cohorts)),h,M)for h,M in product(range(6),range(8)))
  lb+=v;best.append((h,M))
 assert best==[(3,7),(3,7)]
 trains=[]
 for i,(shift,mask) in enumerate(best+[(0,0)]):
  row=[];t=d['baseline_arrivals'][i]+shift
  for u in range(22):
   stop=u in [0,21]or bool(mask>>(u-1)&1)
   dep=t+2*stop
   if i:assert dep>=trains[-1][u][1]+d['headway']
   row.append((t,dep,stop));t=dep+5
  trains.append(row)
 total=F(0);plan=[]
 for s,w in zip(sc,W):
  loads=[[0]*21 for _ in trains];routes=[];v=0
  for p in s['passengers']:
   u=p['origin'];t=p['arrival'];n=p['size']
   dep,i=min((train[u][1],i)for i,train in enumerate(trains)if train[u][2]and train[u][1]>=t)
   assert sum(1 for train in trains if train[u][2]and train[u][1]==dep)==1
   v+=n*(2*(dep-t)+trains[i][-1][0]-dep);routes.append(i)
   for k in range(u,21):loads[i][k]+=n
  forms=[[max(1,(x+19)//20)for x in row]for row in loads]
  assert max(map(max,forms))<=2
  v+=sum(22+14*y for row in forms for y in row)
  for u in range(1,21):
   events=Counter()
   for train,f in zip(trains,forms):
    a,b,stop=train[u];events[a]+=f[u-1];events[b]-=f[u]
    if not stop:assert f[u-1]==f[u]
   q=d['initial_units'][u];assert 0<=q<=d['depot_capacity'][u]
   for t,x in sorted(events.items()):
    q+=x;assert 0<=q<=d['depot_capacity'][u]
  total+=w*v;plan.append(dict(trains=routes,formations=forms,eighths=v))
 assert total==lb,(total,lb)
 return dict(scope='optional stops',value=str(lb/8),lower=math.nextafter(float(lb/8),-math.inf),trains=trains,plan=plan)
