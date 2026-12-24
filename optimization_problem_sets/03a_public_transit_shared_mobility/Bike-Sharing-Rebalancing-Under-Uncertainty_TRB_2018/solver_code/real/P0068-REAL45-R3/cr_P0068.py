from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

c=x['directed_distances_m'];s=x['scenario_station_requests'];K=x['vehicle_capacity_bikes'];N=len(c)-1
P=x['probability_numerators'];d=x['probability_denominator'];ct=F(x['epsilon'])*x['c_min_m']/d
I=range(1,N+1);V=range(N+1);assert sum(P)==d
lim=[math.ceil(F(x['delta'])*v)for v in x['station_capacities']]
lo=[-min(l,b-u) for l,b,u in zip(lim,x['station_capacities'],x['station_targets'])]
hi=[min(l,u)for l,u in zip(lim,x['station_targets'])]
def routeval(routes,cutoff=None):
 cost=sum(c[a][b]for r in routes for a,b in zip([0]+r,r+[0]));fe=0;flows=[];devs=[]
 for w,z in enumerate(s):
  f=[];dv=[None]*N
  for r in routes:
   hist={k:(0,[k])for k in range(K+1)}
   for j in r:
    i=j-1;new={}
    for u,(cost0,path)in hist.items():
     for v in range(max(0,u+z[i]+lo[i]),min(K,u+z[i]+hi[i])+1):
      val=cost0+abs(v-u-z[i])
      if v not in new or val<new[v][0]:new[v]=(val,path+[v])
    hist=new
    if not hist:return None
   val,path=min(hist.values());fe+=P[w]*val;f.append(path)
   for j,u,v in zip(r,path,path[1:]):
    e=v-u-z[j-1];dv[j-1]=[max(0,e),max(0,-e)]
  flows.append(f);devs.append(dv)
 return cost+fe*ct,dict(routes=routes,flows=flows,deviations=devs,encoding='Routes omit depot endpoints. flows[scenario][route] includes depot arcs; deviations[scenario][station-1]=[up,down].')
# For each selected tour the single-commodity flow and deviation subproblem has a TU network matrix.
M=model();arcs=[(i,j)for i in V for j in V if i!=j];y=M.addVars(arcs,vtype='B')
M.setObjective(qs(c[i][j]*y[i,j]for i,j in arcs));M.Params.OutputFlag=0
for i in I:M.addConstr(y.sum(i,'*')==1);M.addConstr(y.sum('*',i)==1)
for l in range(2,N+1):
 for sub in combinations(I,l):M.addConstr(qs(y[i,j]for i in sub for j in sub if i!=j)<=l-1)
def routes_from(a):
 chosen=[(i,j)for i,j in arcs if a[i,j]>.5];succ={i:j for i,j in chosen if i}
 routes=[]
 for i,j in chosen:
  if i:continue
  r=[]
  while j:r.append(j);j=succ[j]
  routes.append(r)
 assert sorted(itertools.chain(*routes))==list(I)
 return routes,chosen
floor=sum(P[w]*sum(max(abs(v)-K,0)for v in z)for w,z in enumerate(s))*ct
best,decision=routeval([[i]for i in I]);lb=floor
save('min',best,decision,lb,method='Feasible depot tours + unavoidable deviation LB')
# Exclude completed tours only after exact recourse evaluation
for k in range(50):
 M.Params.TimeLimit=max(.1,min(left()-10,20));M.optimize()
 if M.Status!=G.OPTIMAL:break
 lb=min(best,max(lb,round(M.ObjVal)+floor))
 if lb>=best:break
 routes,chosen=routes_from(M.getAttr('X',y));res=routeval(routes)
 if res and res[0]<best:
  best,decision=res
  save('min',best,decision,lb,method='Ranked tour costs + exact network recourse',checks=dict(iterations=k+1))
 M.addConstr(qs(y[i,j]for i,j in chosen)<=len(chosen)-1)
if lb>=best:
 save('min',best,decision,best,True,'Integer travel relaxation certified with exact network recourse',dict(exact=str(best)))
else:
 M.Params.OutputFlag=1;M.Params.TimeLimit=max(.1,left()-8)
 # Full extensive MIP for all routes not yet priced. The evaluated prefix remains in the global incumbent.
 for w,z in enumerate(s):
  f=M.addVars(arcs,ub=K);a=M.addVars(I);b=M.addVars(I)
  for i,j in arcs:M.addConstr(f[i,j]<=K*y[i,j])
  for j in I:
   M.addConstr(f.sum(j,'*')-f.sum('*',j)==z[j-1]+a[j]-b[j])
   a[j].UB=hi[j-1];b[j].UB=-lo[j-1];a[j].Obj=b[j].Obj=float(ct*P[w])
 def cb(m,where):
  global best,decision,lb
  if where!=G.Callback.MIPSOL:return
  paths,_=routes_from(m.cbGetSolution(y));res=routeval(paths)
  if res and res[0]<best:best,decision=res
  lb=min(float(best),max(float(lb),m.cbGet(G.Callback.MIPSOL_OBJBND)-1e-5))
  save('min',best,decision,lb,method='Extensive stochastic routing MIP and exact recourse DP')
 M.optimize(cb)
 if M.SolCount:
  res=routeval(routes_from(M.getAttr('X',y))[0]);assert res
  if res[0]<best:best,decision=res
 proved=M.Status in (G.OPTIMAL,G.INFEASIBLE)
 save('min',best,decision,best if proved else min(float(best),max(float(lb),M.ObjBound-1e-5)),proved,'Exact prefix and residual extensive MIP',dict(exact_recourse=str(best)))

