from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# Collapse identical indivisible pieces by true mass and allowed departures.
a=x['classes'];t=x['trucks'];T=len(t);M=model(PID)
y=M.addVars(T,vtype='B')
z={};load=defaultdict(list);fee=gp.LinExpr()
for i,r in enumerate(a):
 w=r['payload_grams'];q=r['count']
 for j in r['eligible']:
  b=min(q,t[j]['payload_limit_grams']//w)
  g=M.addVar(ub=b,vtype='I')
  z[i,j]=g
  M.addConstr(g<=b*y[j])
  load[j].append(w*g)
  fee+=g*w*max(0,j-T+3)
 M.addConstr(qs(z[i,j]for j in r['eligible'])==q)
for j in range(T):
 M.addConstr(qs(load[j])<=t[j]['payload_limit_grams']*y[j])
 fee+=t[j]['fixed_cost']*1000*y[j]
# Component packing inequalities for original lines vs two shared pool arcs.
import networkx as nx
gr=nx.Graph()
for r in a:
 g=r['eligible'][:-2];gr.add_node(g[0]);gr.add_edges_from((g[0],k)for k in g[1:])
for b in nx.connected_components(gr):
 cls=[i for i,r in enumerate(a) if r['eligible'][0]in b]
 W=sum(a[i]['payload_grams']*a[i]['count']for i in cls)
 if len(b)>1:
  M.addConstr(qs(t[j]['payload_limit_grams']*y[j]for j in b)+qs(a[i]['payload_grams']*z[i,j] for i in cls for j in (T-2,T-1))>=W)
M.setObjective(fee/1000);M.Params.MIPGapAbs=0;M.Params.IntFeasTol=1e-9
best=math.inf
def emit(values,bound,proved=False):
 global best
 vals=defaultdict(list);L=Counter()
 for (i,j),q in values.items():
  cnt=round(q)
  if cnt:vals[i].extend([j]*cnt);L[j]+=a[i]['payload_grams']*cnt
 assert all(len(vals[i])==r['count']for i,r in enumerate(a))
 assert all(v<=t[j]['payload_limit_grams'] for j,v in L.items())
 value=sum(t[j]['fixed_cost']*1000+max(0,j-T+3)*v for j,v in L.items())/1000
 if value<best or proved or bound>0:
  save('min',value,dict(assignments=[vals[i] for i in range(len(a))]),max(0,min(value,bound)),proved,'Indivisible lot-class MIP with exact per-piece expansion',dict(pieces=sum(map(len,vals.values())),trucks=len(L),pool=[L[T-2],L[T-1]]))
  best=value
def cb(m,w):
 if w==G.Callback.MIPSOL:
  emit(m.cbGetSolution(z),m.cbGet(G.Callback.MIPSOL_OBJBND))
M.Params.TimeLimit=max(.1,left()-6);M.optimize(cb)
if M.SolCount:emit(M.getAttr('X',z),M.ObjBound,M.Status==G.OPTIMAL)

