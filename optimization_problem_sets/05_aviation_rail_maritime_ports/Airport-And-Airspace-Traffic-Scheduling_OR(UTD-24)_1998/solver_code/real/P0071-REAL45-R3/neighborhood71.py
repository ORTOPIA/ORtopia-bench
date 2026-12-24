import math
import random
import time
from collections import Counter,defaultdict
import gurobipy as gp
from gurobipy import GRB as G, quicksum as qs


def solve(x,initial,deadline):
 def left():return deadline-time.time()
 def model(name='r3'):
  import gurobipy as gp
  m=gp.Model(name);m.Params.OutputFlag=0
  m.Params.Threads=1;m.Params.TimeLimit=max(0,left()-6);m.Params.MIPGap=0;m.Params.NodefileStart=.25
  m.Params.DisplayInterval=60;m.Params.SoftMemLimit=3.4
  return m
 W=x['recovery_minutes'];rates=x['capacity_by_utc_hour'];pred=defaultdict(list)
 fl={i:(a,b)for i,a,b in x['flights']};ids=sorted(fl,key=lambda i:fl[i][1][0])
 for a,b,turn in x['connections']:pred[b].append((a,turn))
 def cap(k,t):return rates[k][((t-1)//60)%24]
 ev={};slots=defaultdict(list)
 for i,(p,b)in fl.items():
  q=[('D/'+p[0],b[0],1),('A/'+p[-1],b[-1],1)]
  for j,k in enumerate(p[1:-1],1):q.extend(('S/'+k,t,t-b[j]+1)for t in range(b[j],b[j+1]))
  for k,t,l in q:slots[k,t].append((i,l))
  ev[i]=[(k,t)for k,t,l in q]
 def validate(dec,bound,method):
  total=Counter()
  for i,d in dec.items():
   assert 0<=d<=W
   assert all(fl[j][1][-1]+dec[j]+turn<=fl[i][1][0]+d for j,turn in pred[i])
   for k,t in ev[i]:total[k,t+d]+=1
  assert all(num<=cap(k,t) for (k,t),num in total.items()) and len(dec)==len(fl)
  cost=sum(dec.values())
  sol=dict(event_times=[[i,[v+dec[i]for v in fl[i][1]]]for i in sorted(fl)])
  return sol
 def greedy(order):
  used=Counter();dec={}
  for i in order:
   if not all(j in dec for j,_ in pred[i]):return None
   l=max([0]+[fl[j][1][-1]+dec[j]+turn-fl[i][1][0]for j,turn in pred[i]])
   for d in range(l,W+1):
    if all(used[k,t+d]<cap(k,t+d) for k,t in ev[i]):
     for k,t in ev[i]:used[k,t+d]+=1
     dec[i]=d;break
   else:return None
  return dec
 best=greedy(ids);validate(best,0,'Full-flight occupancy replay')
 # A nominal occupant removed from an overloaded cell must postpone entry past that cell.
 # Delay never decreases along a flight. Last delay costs at least 1 per minute.
 m=model();m.Params.OutputFlag=0;th=defaultdict(dict)
 for (k,t),conf in slots.items():
  rhs=len(conf)-cap(k,t)
  if rhs<=0:continue
  expr=gp.LinExpr()
  for i,h in conf:
   if h not in th[i]:th[i][h]=m.addVar(ub=1)
   expr+=th[i][h]
  m.addConstr(expr>=rhs)
 for i,a in th.items():
  prev=0;q=None
  for h,z in sorted(a.items()):
   z.Obj=h-prev
   if q is not None:m.addConstr(q>=z)
   q=z;prev=h
 m.optimize();assert m.Status==G.OPTIMAL
 lb=math.ceil(m.ObjVal-1e-4)
 validate(best,lb,'Nominal conflict delay cover lower bound + full schedule replay')
 # Recursively improve interacting flights on small space-time slices. Rolling exact time-slot assignment
 # for each fully re-validated joint shift neighborhood; the fixed-offset IP bound is not published.
 warmplan={i:ts[0]-fl[i][1][0] for i,ts in initial['event_times']}
 if sum(warmplan.values())<sum(best.values()):
  validate(warmplan,lb,'Revalidated full initial schedule and conflict cover');best=warmplan
 occ=Counter((k,t+best[i])for i in ids for k,t in ev[i])
 rng=random.Random(771860);it=0
 while left()>8:
  it+=1
  large=sorted(ids,key=lambda i:best[i]+rng.uniform(0,9),reverse=True)[:150]
  top=rng.choice(large)
  day=fl[top][1][0];window=rng.choice([32,48,77,105,138,180])
  items=sorted((i for i in ids if abs(fl[i][1][0]-day)<window),key=lambda i:abs(fl[i][1][0]-day))[:270]
  # Alternate time windows with connection chains and flights sharing
  # the delayed flight's congestion resources, even outside the window.
  if it%3:
   ranked=Counter()
   for k,t in ev[top]:
    for dt in range(-5,6):
     for v,h in slots.get((k,t+dt),[]):ranked[v]+=1
   for i in list(ranked)+[top]:
    for v,_ in pred[i]:ranked[v]+=2
   items=list(dict.fromkeys([top]+[v for v,_ in ranked.most_common(215)]+items))[:355]
  active=set(items)
  for i in items:
   for k,t in ev[i]:occ[k,t+best[i]]-=1
  g=model();g.Params.OutputFlag=0;g.Params.TimeLimit=min(left()-4,28)
  cand={};ass={};conflict=defaultdict(list)
  for i in items:
   options=list(range(min(W+1,max(24,best[i]+15))))+[best[i]]
   options=[a for a in sorted(set(options)) if all(occ[k,t+a]<cap(k,t+a)for k,t in ev[i])]
   cand[i]=g.addVars(options,vtype='B',obj={k:k for k in options})
   g.addConstr(cand[i].sum()==1)
   ass[i]=qs(j*z for j,z in cand[i].items())
   for j,z in cand[i].items():
    z.Start=int(j==best[i])
    for k,t in ev[i]:conflict[k,t+j].append(z)
  for (k,t),l in conflict.items():
   n0=cap(k,t)-occ[k,t]
   if len(l)>n0:g.addConstr(qs(l)<=n0)
  for a,b,turn in x['connections']:
   if a in active or b in active:g.addConstr(ass.get(a,best[a])-ass.get(b,best[b])<=fl[b][1][0]-fl[a][1][-1]-turn)
  if left()>7:
   g.Params.TimeLimit=max(.1,min(left()-4,15));g.optimize()
   if g.SolCount and g.ObjVal<sum(best[i]for i in items)-.5:
    for i in items:best[i]=round(ass[i].getValue())
    validate(best,lb,'Rolling exact slot subproblems, full replay and nominal conflict covering relaxation')
  g.dispose()
  for i in items:
   for k,t in ev[i]:occ[k,t+best[i]]+=1
  if sum(best.values())<=lb:break
 return validate(best,lb,'')
