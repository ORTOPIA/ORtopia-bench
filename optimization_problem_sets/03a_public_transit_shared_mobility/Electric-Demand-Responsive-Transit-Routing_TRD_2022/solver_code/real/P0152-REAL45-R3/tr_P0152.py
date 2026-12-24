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

"""Continuous charging/time MILP on selected feeder routes; independent assignment relaxation."""
from scipy.optimize import linear_sum_assignment
import numpy as np
N=len(x['s']);P=range(1,N+1);K=range(x['K']);T=range(x['pi_max']);s=[0]+x['s'];b=[0]+[a/60 for a in x['b_seconds']]
t=np.asarray(x['travel_seconds'])/60;cap=float(x['battery_kwh']);rate=float(x['theta_kwh_per_min']);lo=float(x['soc_lo'])*cap;hi=float(x['soc_up'])*cap
C,R,D,L,U=map(float,x['lambda_']);M=x['T_max_min']
empty=(float(x['alpha_kw_per_kg'])*x['mass_empty_with_attendant_kg']+float(x['beta_kw']))/60
extra=float(x['alpha_kw_per_kg'])*x['passenger_kg']/60
def route(sequence):
 tm=e=load=0;pickup=[];loads=[]
 for a,v in zip((0,)+sequence,sequence+(0,)):
  load+=s[a];tm+=t[a,v];e+=(empty+load*extra)*t[a,v];loads.append(load)
  if v:pickup.append(tm)
 return tm,e,pickup,loads
lb=[]
for h in range(ceil(sum(s)/x['seats']),len(K)*len(T)+1):
 ids=list(P)+[0]*h
 a=t[np.ix_(ids,ids)].copy();a[a==0]=1e6
 row,col=linear_sum_assignment(a)
 travel=float(a[row,col].sum());energy=empty*travel
 lb.append(C*ceil(h/len(T))+R*h+L*travel+U*max(0,energy-len(K)*(hi-lo))/rate)
# Independent shortest possible pickup from depot, even allowing transit detours.
dist=t.copy()
for i in range(N+1):dist=np.minimum(dist,dist[:,i,None]+dist[None,i,:])
lower=min(lb)+D*sum(s[i]*max(0,dist[0,i]-b[i]) for i in P)
assert N==36 and len(K)==4 and len(T)==3 and sum(s)>9*x['seats']
groups=[tuple(range(v,v+3))for v in range(1,N+1,3)]
def record(schedule):
 total=C*len(K);seen=set();dec=[];ordering={}
 for k,trips in enumerate(schedule):
  E=hi;clock=0;result=[]
  for i,(seq,start,charge) in enumerate(trips):
   dur,eng,offset,loads=route(seq);times=[start+t for t in offset];end=start+dur
   assert not seen.intersection(seq) and max(loads)<=x['seats']
   seen.update(seq);ordering.update({str(p):j+1 for j,p in enumerate(seq)})
   assert start>=clock-1e-6 and end-(result[-1]['depot_arrival'] if i else 0)<=M+1e-6
   ea=E-eng;assert lo-1e-6<=ea<=hi+1e-6
   nxt=trips[i+1][1] if i+1<len(trips) else end
   gap=nxt-end;idle=gap-charge;short=(hi-ea)/rate-charge;sw=int(idle>1e-6 or short<=1)
   assert charge>=-1e-7 and idle>=-1e-6 and 1-sw-1e-6<=short<=(1 if sw else x['M'])+1e-6
   if not sw:assert idle<1e-6
   total+=R+D*sum(s[p]*abs(u-b[p]) for p,u in zip(seq,times))+L*dur+U*charge
   result.append(dict(route=[0]+list(seq)+[0],departure=start,pickup=times,load=loads,depot_arrival=end,travel=dur,energy_kWh=eng,departure_soc=E/cap,arrival_soc=ea/cap,charge_min=charge,wait_after_min=max(0,idle),h=sw))
   clock=end+charge;E=ea+charge*rate;assert E<=hi+1e-6
  dec.append(dict(vehicle=k,initial_wait_min=trips[0][1],trips=result,terminal_soc=E/cap))
 assert len(seen)==N
 save('min',total,dict(vehicles=dec,mu=ordering,time_unit='minutes',initial_depot=0),lower,False,'Feeder route and time optimization with exact battery replay; assignment and energy lower bound',dict(requests=N,used_vehicles=len(K),lower_by_trip_count=lb))
def seed():
 schedule=[]
 order=sorted(groups,key=lambda g:sum(b[p] for p in g))
 for k in K:
  trips=[];clock=0.
  for i in T:
   seq=order[k+4*i];dur,e,off,_=route(seq);charge=e/rate if i<2 else 0.
   trips.append((seq,clock,charge));clock+=dur+charge
  schedule.append(trips)
 record(schedule);return schedule
init=seed()
def optimize(routes,limit,exact=None):
 m=model();m.Params.OutputFlag=0
 A={};start={};charge={};finish={};E={};terms=[];choices=defaultdict(list)
 for seq in routes:
  for p in seq:choices[p].append(seq)
 data={r:route(r) for r in routes}
 for k in K:
  prev=0.;bat=hi
  for i in T:
   launch=[];dur=[];eng=[];row=[]
   for seq in routes:
    length,e,offset,_=data[seq]
    if exact is not None and (seq,i)not in exact:continue
    v=A[k,i,seq]=m.addVar(vtype='B');v.Start=int(seq==init[k][i][0]);row.append(v)
    a=m.addVar();m.addConstr(a<=((i+1)*M-length)*v)
    launch.append(a);dur.append(length*v);eng.append(e*v)
    for p,off in zip(seq,offset):
     dev=m.addVar();m.addConstr(dev>=a+(off-b[p])*v);m.addConstr(dev>=(b[p]-off)*v-a);terms.append(D*s[p]*dev)
   m.addConstr(qs(row)==1);start[k,i]=qs(launch)
   finish[k,i]=start[k,i]+qs(dur)
   m.addConstr(finish[k,i]-prev<=M)
   if i:
    wait=start[k,i]-prev-charge[k,i-1]
    m.addConstr(wait>=0);m.addConstr(wait<=M*sw)
   arr=m.addVar(lb=lo,ub=hi);m.addConstr(arr==bat-qs(eng))
   sw=m.addVar(vtype='B');c=charge[k,i]=m.addVar(ub=0 if i==len(T)-1 else (hi-lo)/rate)
   bat=m.addVar(lb=lo,ub=hi);m.addConstr(bat==arr+rate*c)
   m.addConstr((hi-bat)/rate<=1+100*(1-sw));m.addConstr((hi-bat)/rate>=1-sw)
   terms.extend([L*qs(dur),U*c]);prev=finish[k,i]
 for p in P:m.addConstr(qs(A[k,i,seq] for k in K for i in T for seq in choices[p] if (k,i,seq) in A)==1)
 # Identical vehicles; give the first run with lower group index priority.
 for k in range(len(K)-1):
  m.addConstr(qs(min(r)*(A[k,0,r]-A[k+1,0,r]) for r in routes if (k,0,r) in A)<=0)
 m.setObjective(qs(terms))
 def publish():
  sch=[]
  for k in K:
   row=[]
   for i in T:
    r=next(r for r in routes if (k,i,r) in A and A[k,i,r].X>.5);row.append((r,start[k,i].getValue(),max(0.,charge[k,i].X)))
   sch.append(row)
  record(sch);return sch
 m.Params.TimeLimit=max(.2,min(left()-15,limit));m.Params.MIPFocus=1;m.optimize()
 print('restricted schedule',m.Status,m.SolCount,m.Runtime)
 if m.SolCount:res=publish()
 else:res=init
 if exact is not None:
  assert m.SolCount>0
  bound=min(b0['value'],m.ObjBound+len(K)*(C+len(T)*R));best=read(OUT/'best.json')
  proof=m.Status==2 and abs(best['value']-bound)<1e-5
  checks.update(reduced_order_count=len(routes),solver_status=m.Status,final_model_bound=bound)
  item=json.loads(gzip.decompress((OUT/best['file']).read_bytes()))['decisions']
  save('min',best['value'],item,min(best['value'],bound),proof,'Complete ordered-route enumeration, reduced costs and partition elimination, exact remaining trip-time and battery MILP',checks)
 m.dispose();return res
if not (OUT/"best.json").exists():init=optimize([tuple(sorted(g,key=lambda i:b[i]))for g in groups],8)
if read(OUT/"best.json")["value"]>2010:init=optimize([r for g in groups for r in permutations(g)],150)

from nw_P0152_routes import cover
if left()>160:
 b0=read(OUT/'best.json')
 lower,checks,role,earliest=cover(x,t,b,s,empty,extra,hi-lo,model,left,b0['value'])
 current=read(OUT/'best.json')
 decision=json.loads(gzip.decompress((OUT/current['file']).read_bytes()))['decisions']
 save('min',current['value'],decision,lower,False,'Multi-trip battery replay + all feasible ordered passenger subsets route-partition lower bound',checks)


 exact=set()
 for (members,i),threshold in role.items():
  for seq in permutations(members):
   dur,e,off,_=route(seq)
   if dur>M+1e-7 or e>hi-lo+1e-7:continue
   targets=[b[p]-u for p,u in zip(seq,off)]
   dev=min(sum(s[p]*abs(max(t0,earliest[i])-u) for p,u in zip(seq,targets)) for t0 in targets)
   if D*dev+L*dur+U*e/rate+R<=threshold+1e-6:exact.add((seq,i))
 routes=sorted(set(seq for seq,i in exact))
 print('reduced orders',len(routes),'role pairs',len(exact),flush=True)
 init=[[(tuple(a['route'][1:-1]),a['departure'],a['charge_min'])for a in v['trips']] for v in decision['vehicles']]
 optimize(routes,left()-20,exact)
