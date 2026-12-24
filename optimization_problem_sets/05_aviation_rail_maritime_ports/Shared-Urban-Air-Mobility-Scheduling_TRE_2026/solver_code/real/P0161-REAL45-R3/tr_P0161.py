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

"""UAM event networks. Bounds permit arbitrary ticks via a service-window relaxation."""
d=x['completed_model_data'];P=d['passengers'];I=range(len(P));K=d['vehicles'];V=d['nodes'];base=d['base']
pairs=list(permutations(V,2));H=round(d['horizon_minutes']/d['tick_minutes']);turn=round(d['turnaround_minutes']/d['tick_minutes'])
clock=lambda t:round(t*10)
duration={(a,b):clock(d['flight_minutes'][f'{a}_{b}']) for a,b in pairs};startmin=min(duration.values());steps=min(d['route_slots'],H//(turn+startmin))
energy={(a,b):d['energy'][f'{a}_{b}'] for a,b in pairs};price={(a,b):d['cost'][f'{a}_{b}'] for a,b in pairs}
assert turn==100 and d['tick_minutes']==.1 and d['corridor_capacity']==1
assert 2*max(energy.values())<=min(d['battery_capacity']-d['minimum_battery'],d['charge_per_minute']*turn*.1)
assert set(d['vertistops'])=={1}
gain=[p['fs' if p['so_a'] else 'fd']+p['p_a'] for p in P];loss=sum(p['p_a']for p in P)
ear=[clock(p['dt_a'])for p in P];latest=[min(clock(p['latest_dep']),t+clock(d['max_wait_minutes']))for p,t in zip(P,ear)]
def segments(i,transfer):
 p=P[i];a,b=p['op_a'],p['dp_a']
 if not transfer:return [(a,b,0)]
 c=3-a-b;return [(a,c,0),(c,b,duration[a,c]+turn)]
def bound():
 m=model();m.Params.OutputFlag=0
 rows=defaultdict(list);obj=-loss
 for i,p in enumerate(P):
  choices=[]
  for transfer in range(1+p['so_a']):
   z=m.addVar(vtype='B');choices.append(z);obj+=gain[i]*z
   for a,b,g in segments(i,transfer):rows[a,b].append((i,z,ear[i]+g,latest[i]+g))
  m.addConstr(qs(choices)<=1)
 units={};mandatory=defaultdict(list)
 for a,b in pairs:
  r=rows[a,b];legs=[];coverage=defaultdict(list);flying=defaultdict(list)
  for l in (1,2):
   for idx in combinations(range(len(r)),l):
    if sum(P[r[i][0]]['q_a'] for i in idx)>d['seat_capacity']:continue
    s=max(r[i][2]for i in idx);t=min(r[i][3] for i in idx)
    if s>t:continue
    u=m.addVar(vtype='B');legs.append(u)
    for j in idx:coverage[j].append(u)
    # [t,s+dur) is unavoidable for any departure in [s,t].
    for h in range((t+9)//10,(s+duration[a,b]+9)//10):flying[h].append(u)
    for h in range((t+9)//10,(s+duration[a,b]+turn+9)//10):mandatory[h].append(u)
  for v in flying.values():m.addConstr(qs(v)<=1)
  for i,row in enumerate(r):m.addConstr(qs(coverage[i])==row[1])
  units[a,b]=qs(legs)+m.addVar(vtype='I')
  obj-=units[a,b]*price[a,b]
 for v in mandatory.values():m.addConstr(qs(v)<=len(K))
 for a in V:m.addConstr(qs(units[a,b]-units[b,a]for b in V if b!=a)==0)
 m.setObjective(obj,G.MAXIMIZE);m.Params.TimeLimit=min(left()-30,30);m.optimize();ub=m.ObjBound;m.dispose()
 print('Full-window assignment upper bound',ub,flush=True);return ub
upper=bound()
def replay(allpaths,passengers):
 fields=[];occupied=Counter();pads=Counter(base);cost=0.;events=defaultdict(list);fl=defaultdict(list);seen={}
 for i,evs in passengers.items():
  assert len(evs)==1 or P[i]['so_a']
  for e in evs:fl[e].append(i)
 for k,path in enumerate(allpaths):
  path=sorted(path,key=lambda z:z[2]);cur=base[k];t=0;soc=d['battery_capacity'];out=[]
  assert len(path)in range(1,steps+1)
  for j,e in enumerate(path):
   a,b,u=e;v=u+duration[a,b]
   assert cur==a and u>=t+turn and v<=H
   q=min(d['battery_capacity']-soc,(u-t)*.1*d['charge_per_minute']) if a in d['vertiports'] and j else 0
   soc+=q-energy[a,b];assert d['minimum_battery']<=soc<=d['battery_capacity']
   cost+=price[a,b];events[u].append((a,-1));events[v].append((b,1))
   for h in range(u+1,v+1):occupied[a,b,h]+=1
   assert len(fl[e])<=2 and sum(P[i]['q_a']for i in fl[e])<=d['seat_capacity']
   for i in fl[e]:
    if e==passengers[i][0]:
     assert t<=ear[i]<=u<=latest[i]
     assert a==P[i]['op_a'] and passengers[i][-1][1]==P[i]['dp_a'];seen[i]=(k,j+1)
    else:assert seen[i]==(k,j) and u-t==turn
   out.append(dict(origin=a,destination=b,departure_tick=u,arrival_tick=v,charge=q,battery_after=soc,groups=fl[e]))
   cur=b;t=v
  assert cur==base[k];fields.append(out)
 assert max(occupied.values())<=1 and set(seen)==set(passengers)
 for h in sorted(events):
  for a,j in events[h]:pads[a]+=j
  assert all(0<=pads[a]<=d['pad_capacity'][str(a)]for a in V)
 gross=sum(gain[i]for i in seen)-loss
 dec=dict(aircraft=fields,group_service=[dict(group=i,accepted=i in seen,aircraft_and_first_position=seen.get(i),transfer=len(passengers.get(i,[]))==2)for i in I],indexing='Aircraft, node and group indices start at 0. Positions start at 1. Tick = 0.1 min. Ground at tick h follows all events strictly before h. Unused slots retain the last arrival and battery, with no charges or flights.')
 save('max',gross-cost,dec,upper,abs(upper-gross+cost)<1e-7,'Aircraft event-network scheduling, service-window packing and node balance upper bound',dict(accepted=len(seen),fare_net=gross,flight_cost=cost,aircraft_movements=sum(map(len,fields)),full_grid_checked=H))
def initialize():
 paths=[]
 for k,b in enumerate(base):
  a=[2,1,0,0][k];t=[170,200,200,170][k]
  paths.append([(b,a,t),(a,b,t+duration[b,a]+turn)])
 return paths
prior=initialize();replay(prior,{})
def optimize(step,transfer,ferry,secs,prev,full=False):
 m=model();m.Params.OutputFlag=0;m.Params.MIPFocus=1;m.Params.Heuristics=.35
 E=set(e for row in prev for e in row);serv=defaultdict(list);ticket={};obj=-loss
 for i,p in enumerate(P):
  hi=latest[i] if full else min(latest[i],ear[i]+turn);zz=[]
  for flag in range(1+min(p['so_a'],transfer)):
   for t in sorted(set(range(ear[i],hi+1,step))|{hi}):
    trips=tuple((a,b,t+g)for a,b,g in segments(i,flag))
    u=ticket[i,trips]=m.addVar(vtype='B');zz.append(u)
    for e in trips:serv[e].append((i,u));E.add(e)
  m.addConstr(qs(zz)<=1);obj+=gain[i]*qs(zz)
 for a,b in pairs:
  for h in range(turn,H-duration[a,b]+1,ferry):E.add((a,b,h))
 E=sorted(E,key=lambda a:(a[2],a[0],a[1]));Y={};occupied=defaultdict(list);pad=defaultdict(lambda:defaultdict(list));calls=defaultdict(lambda:defaultdict(list))
 for e in E:
  a,b,t=e;end=t+duration[a,b];active=[]
  for k in K:
   u=Y[k,e]=m.addVar(vtype='B');u.Start=int(e in prev[k]);active.append(u)
   calls[k,a][t].append(-u);calls[k,b][end+turn].append(u)
  f=qs(active);obj-=price[a,b]*f;occupied[a,b].append((t,end,f));pad[a][t].append(-f);pad[b][end].append(f)
  if serv[e]:
   m.addConstr(qs(v for i,v in serv[e])<=2*f)
   m.addConstr(qs(P[i]['q_a']*v for i,v in serv[e])<=d['seat_capacity']*f)
 for (i,es),u in ticket.items():
  if es[0][-1]>ear[i]+turn:
   # Delays exceeding the turnaround are allowed only if the previous
   # aircraft position has arrived no later than the request itself.
   a,b,t=es[0]
   for k in K:
    late=qs(v for tt in range(ear[i]+turn+1,t+1) for v in calls[k,a][tt] if isinstance(v,gp.Var))
    m.addConstr(u+Y[k,es[0]]+late<=2)
  if len(es)>1:
   for k in K:m.addConstr(Y[k,es[0]]+u<=1+Y[k,es[1]])
 for k in K:
  count=qs(Y[k,e] for e in E);m.addConstr(count>=1);m.addConstr(count<=steps)
  for v in V:
   z=int(v==base[k])
   for t,row in sorted(calls[k,v].items()):
    nxt=m.addVar(ub=1);m.addConstr(nxt==z+qs(row));z=nxt
   m.addConstr(z==int(v==base[k]))
 for a in V:
  z=base.count(a)
  for t,row in sorted(pad[a].items()):
   nxt=m.addVar(ub=d['pad_capacity'][str(a)]);m.addConstr(nxt==z+qs(row));z=nxt
 for edge,rows in occupied.items():
  for t,_,_ in rows:m.addConstr(qs(f for l,r,f in rows if l<=t<r)<=d['corridor_capacity'])
 m.setObjective(obj,G.MAXIMIZE);last=[0.]
 def emit(get):
  paths=[[e for e in E if get(Y[k,e])>.5]for k in K]
  chosen={i:es for (i,es),u in ticket.items() if get(u)>.5}
  replay(paths,chosen);return paths
 def cb(M,w):
  if w==G.Callback.MIPSOL and time.time()>last[0]+10:
   last[0]=time.time()
   try:emit(M.cbGetSolution)
   except Exception:
    import traceback;traceback.print_exc()
 print('discrete departure opportunities',len(E),secs,flush=True)
 m.Params.TimeLimit=min(secs,max(.2,left()-15));m.optimize(cb)
 if m.SolCount:prev=emit(lambda v:v.X)
 m.dispose();return prev
for settings in [] if (OUT/'best.json').exists() else [(50,0,150,45),(25,1,100,180),(10,1,60,600),(5,1,40,3600)]:
 if left()<60:break
 prior=optimize(*settings,prior)

def relax(clockstep,limit):
 # Every full-resolution flight maps into a bucket by flooring its
 # departure. Permit aircraft to be reusable at the earliest possible
 # bucket; count mandatory parking using latest possible arrival instead.
 h=clockstep;M=H//h;m=model();m.Params.MIPFocus=2;m.Params.Heuristics=.05
 e={};incoming=defaultdict(list);land=defaultdict(list);outgoing=defaultdict(list)
 obj=-loss;book=defaultdict(list)
 for i,j in pairs:
  dur=duration[i,j]
  for t in range(turn//h,(H-dur)//h+1):
   a=m.addVar(vtype='B');e[i,j,t]=a
   incoming[j,t+(dur+turn)//h].append(a)
   land[j,t+math.ceil(dur/h)].append(a)
   outgoing[i,t].append(a);obj-=price[i,j]*a
  for t in range(turn//h,(H-dur)//h+1):
   # All departures within floor(duration/h) consecutive slots must
   # be separated because even the largest difference is less than dur.
   m.addConstr(qs(e[i,j,k]for k in range(max(turn//h,t-dur//h+1),t+1))<=1)
 for i in V:
  ready=park=base.count(i)
  for t in range(turn//h,M+1):
   r=m.addVar(ub=len(K));p=m.addVar(lb=-len(K),ub=d['pad_capacity'][str(i)])
   m.addConstr(r==ready+qs(incoming[i,t])-qs(outgoing[i,t]))
   m.addConstr(p==park+qs(land[i,t])-qs(outgoing[i,t]));ready=r;park=p
  m.addConstr(qs(y for (a,b,t),y in e.items() if a==i)==qs(y for (a,b,t),y in e.items() if b==i))
 for i,g in enumerate(P):
  options=[]
  for f in range(1+g['so_a']):
   cand=set()
   for u in range(ear[i],latest[i]+1):
    legs=tuple((a,b,(u+o)//h) for a,b,o in segments(i,f))
    if legs in cand or not all(l in e for l in legs):continue
    cand.add(legs);y=m.addVar(vtype='B');options.append(y)
    for l in legs:book[l].append((i,y))
  m.addConstr(qs(options)<=1);obj+=gain[i]*qs(options)
 for edge,R in book.items():
  m.addConstr(qs(y for i,y in R)<=2*e[edge]);m.addConstr(qs(P[i]['q_a']*y for i,y in R)<=d['seat_capacity']*e[edge])
  for i in set(i for i,u in R):m.addConstr(qs(y for j,y in R if i==j)<=e[edge])
 m.setObjective(obj,G.MAXIMIZE);m.Params.TimeLimit=max(.2,min(left()-18,limit));m.optimize()
 ub=m.ObjBound;print('anonymous bound',h,ub,m.Status,flush=True);m.dispose();return ub
for h,secs in [] if read(OUT/'best.json')['bound']<=1540.000001 else [(10,60),(5,100),(2,300),(1,800)]:
 if left()<40:break
 upper=min(upper,relax(h,secs))
 b=read(OUT/'best.json');amount=b['value']
 dec=json.loads(gzip.decompress((OUT/b['file']).read_bytes()))['decisions']
 # All objective coefficients are multiples of 0.025.
 assert all(abs(40*t-round(40*t))<1e-8 for t in list(price.values())+gain+[loss])
 upper=math.floor(40*upper+1e-5)/40
 save('max',amount,dec,upper,abs(amount-upper)<1e-6,'Feasible aircraft event network + all-service, unlabeled fleet relaxation, exact 0.025 tariff lattice',dict(b['checks'],relaxation_tick_buckets=h))
 if amount>=upper-1e-6:break


for step,ferry,cap in [] if int(RUN)>=4 else [(10,60,45),(5,40,80),(2,30,120),(1,20,150)]:
 if left()<60:break
 b=read(OUT/'best.json');upper=b['bound']
 if b['proof']:break
 old=json.loads(gzip.decompress((OUT/b['file']).read_bytes()))['decisions']
 prior=[[(v['origin'],v['destination'],v['departure_tick'])for v in row]for row in old['aircraft']]
 prior=optimize(step,1,ferry,cap,prior,True)

if left()>120:
 exec((ROOT/'nw_P0161_lift.py').read_text(encoding='utf-8-sig'))
 upper=min(upper,read(OUT/'best.json')['bound'])
 archived()
 if not read(OUT/'best.json')['proof']:
  exec((ROOT/'nw_P0161_proof.py').read_text(encoding='utf-8-sig'))
  upper=min(upper,read(OUT/'best.json')['bound'])
  archived()
