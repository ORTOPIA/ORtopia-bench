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

p=x['parameters'];R=x['route'];T=x['terminal_order'];B=x['roster'];D=x['duties'];L=x['block_line'];fleet=Counter(L.values())
K=p['batteries'];C=p['chargers'];d=float(p['discount'])
def annual(n):return d/(1-(1+d)**(-n))
def fixed(a):return a['unit_cost_usd']*annual(a['lifetime_years'])+a.get('annual_maintenance_usd',0)
station=p['station_cost']*annual(p['station_life'])+p['station_maintenance']
lo,hi=float(p['socmin']),float(p['socmax']);delta=float(F(p['delta']));PM=max(c['power_kw']for c in C)
m=model()
xx=m.addVars(R,range(len(K)),vtype='B');yy=m.addVars(T,range(len(C)),vtype='B');n=m.addVars(T,range(len(C)),vtype='I')
peak=m.addVars(T,[0,1]);cap={};power={}
cost=0
for r in R:
 m.addConstr(xx.sum(r,'*')==1)
 cap[r]=qs(xx[r,k]*a['capacity_kwh']for k,a in enumerate(K))
 cost+=fleet[r]*qs(xx[r,k]*fixed(a)for k,a in enumerate(K))
for t in T:
 m.addConstr(yy.sum(t,'*')<=1)
 power[t]=qs(yy[t,k]*a['power_kw']for k,a in enumerate(C))
 bound=sum(fleet[r]for r in R if any(h['dest']==t for b in B if L[b]==r for h in D[b]))
 cost+=station*yy.sum(t,'*')+12*(p['peak_demand']*peak[t,1]+p['offpeak_demand']*peak[t,0])
 for k,a in enumerate(C):
  m.addConstr(n[t,k]<=bound*yy[t,k]);m.addConstr(n[t,k]>=yy[t,k])
  cost+=n[t,k]*fixed(a)
cells=defaultdict(list);v={};soc={}
for b in B:
 c=cap[L[b]];last=hi*c
 for j,h in enumerate(D[b]):
  t=h['dest'];a=last-h['worst_Wh']/1000
  m.addConstr(a>=lo*c)
  terms=[]
  for i,sec in h['cells']:
   on=int(((i-1)//240)%24 in p['peak_hours'])
   var=v[b,j,i]=m.addVar(ub=PM);m.addConstr(var<=power[t])
   cells[t,i,on].append((var,sec));terms.append(var*(sec/3600))
   cost+=365*float(p['peak_price' if on else 'offpeak_price'])*(sec/3600)*var
  last=soc[b,j]=m.addVar();m.addConstr(last==a+qs(terms));m.addConstr(last<=hi*c)
for (t,i,on),terms in cells.items():
 m.addConstr(qs(var*(sec/3600/delta)for var,sec in terms)<=peak[t,on])
 m.addConstr(qs(var for var,sec in terms)<=qs(n[t,k]*a['power_kw']for k,a in enumerate(C)))
 if len(terms)>1:
  z=m.addVars(len(terms),vtype='B')
  m.addConstr(z.sum()<=n.sum(t,'*'))
  for l,(var,sec)in enumerate(terms):m.addConstr(var<=PM*z[l])
m.setObjective(cost)
m.update();m.Params.MIPFocus=1
allvars=m.getVars();index={v.VarName:v.index for v in []}
def record(vec,bound,proof=False):
 f=lambda a:vec[a.index]
 battery={r:next(k for k in range(len(K)) if f(xx[r,k])>.5)for r in R}
 design={t:{'charger':next((k for k in range(len(C))if f(yy[t,k])>.5),None),'count':round(sum(f(n[t,k])for k in range(len(C))))}for t in T}
 schedules={};bill=sum(fleet[r]*fixed(K[battery[r]])for r in R)
 load=defaultdict(float);occ=Counter()
 for b in B:
  c=K[battery[L[b]]]['capacity_kwh'];last=hi*c;out=[]
  for j,h in enumerate(D[b]):
   t=h['dest'];a=last-h['worst_Wh']/1000;last=a;pw={}
   for i,sec in h['cells']:
    w=f(v[b,j,i])
    if w<=1e-8:continue
    assert design[t]['count'] and w<=C[design[t]['charger']]['power_kw']+1e-6
    on=int(((i-1)//240)%24 in p['peak_hours']);last+=w*sec/3600
    occ[t,i]+=1;assert occ[t,i]<=design[t]['count']
    load[t,i,on]+=w*sec/3600/delta;pw[i]=w
    bill+=365*float(p['peak_price'if on else 'offpeak_price'])*w*sec/3600
   assert a>=lo*c-1e-5 and last<=hi*c+1e-5
   out.append(dict(arrival=a,departure=last,p_kw=pw))
  schedules[b]=out
 peaks={}
 for t in T:
  if design[t]['count']:bill+=station+design[t]['count']*fixed(C[design[t]['charger']])
  peaks[t]=[max([0]+[w for (tt,i,o),w in load.items()if tt==t and o==q])for q in (0,1)]
  bill+=12*(peaks[t][0]*p['offpeak_demand']+peaks[t][1]*p['peak_demand'])
 save('min',bill,dict(battery=battery,design=design,schedules=schedules,peak_off_on_kw=peaks,omitted='Unlisted power and occupancy zero. Positive power implies occupancy and event.'),max(0,bound),proof,'Shared terminal charging MILP, 15-second cells, annualized from discounted investment',dict(legs=len(soc),cells=len(v)))
def cb(m,where):
 if where==G.Callback.MIPSOL:
  record(m.cbGetSolution(allvars),m.cbGet(G.Callback.MIPSOL_OBJBND))
solve(m,cb)
if m.SolCount:record(m.getAttr('X',allvars),m.ObjBound,m.Status==G.OPTIMAL)

