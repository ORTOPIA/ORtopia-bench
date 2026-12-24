from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# Extended formulation with 0/1/2 paid feeders as transportation intermediates.
orders=x['orders'];paths=x['paths'];capacity=x['capacity'];pen=x['unserved_penalty_usd']
S=defaultdict(list);orig=[];dest=[];month=[]
for j,path in enumerate(paths):
 a=path[0].split('.')[1];b=path[-1].split('.')[2];t=int(path[-1][:2])
 orig.append(a);dest.append(b);month.append(t)
 for u,v in product((a,None),(b,None)):S[t,u,v].append(j)
def profit(i,j):
 _,_,a,b,q,c,t,h,f=orders[i]
 return c+pen-h*abs(t-month[j])-f*((orig[j]!=a)+(dest[j]!=b))-2*len(paths[j])
base=-sum(q[4]for q in orders)*pen
supply=sum(capacity.values());byprice=sorted(range(len(orders)),key=lambda i:-orders[i][5])
def audit(alloc,ub,cert,method):
 use=Counter();shipped=Counter();val=base
 for i,j,q in alloc:
  assert q>0 and int(q)==q
  shipped[i]+=q;val+=profit(i,j)*q
  for k in paths[j]:use[k]+=q
 assert all(q<=orders[i][4]for i,q in shipped.items())
 assert all(q<=capacity[k] for k,q in use.items())
 save('max',val,dict(shipped=alloc),max(val,ub),cert,method,dict(shipped=sum(shipped.values()),saturated=sum(q==capacity[k]for k,q in use.items()),active_legs=len(use)))
# Any delivery consumes at least one flight leg, and the planning credit cannot exceed revenue + nonshipment penalty less 2.
avail=supply;ub=base
for i in byprice:
 q=min(orders[i][4],avail);ub+=q*(orders[i][5]+pen-2);avail-=q
remaining=Counter(capacity);alloc=[];zleft=[o[4]for o in orders];pos=0
for j in sorted(range(len(paths)),key=lambda j:(len(paths[j]),-min(capacity[k]for k in paths[j]))):
 lim=min(remaining[k]for k in paths[j])
 while lim and pos<len(byprice):
  i=byprice[pos];q=min(lim,zleft[i]);alloc.append([i,j,q])
  for k in paths[j]:remaining[k]-=q
  zleft[i]-=q;lim-=q
  if zleft[i]==0:pos+=1
audit(alloc,ub,False,'Greedy full-network flow with fleet-wide capacity upper bound')
M=model();M.ModelSense=-1;M.ObjCon=base;M.Params.Presolve=1
# Each contract chooses a hub labelled by its paid endpoint mismatches. A paid mismatch may match as well, never improving its profit.
lhs=defaultdict(list);rhs=defaultdict(list);leg=defaultdict(list)
starts=Counter();ship=Counter()
for i,j,q in alloc:
 _,_,a,b,*_=orders[i];port=(month[j],a if a==orig[j]else None,b if b==dest[j]else None)
 starts[i,port]+=q;ship[port,j]+=q
for i,(_,_,a,b,q,c,t,h,f)in enumerate(orders):
 these=[]
 for m in range(1,13):
  for u,v in product((a,None),(b,None)):
   tag=m,u,v
   if tag not in S:continue
   z=M.addVar(vtype='I',obj=c+pen-h*abs(m-t)-f*((u is None)+(v is None)),ub=q)
   z.Start=starts[i,tag]
   these.append(z);lhs[tag].append((i,z))
 M.addConstr(qs(these)<=q)
for tag,l in lhs.items():
 for j in S[tag]:
  z=M.addVar(vtype='I',obj=-2*len(paths[j]));z.Start=ship[tag,j];rhs[tag].append((j,z))
  for k in paths[j]:leg[k].append(z)
 M.addConstr(qs(z for _,z in l)==qs(z for _,z in rhs[tag]))
for k,links in leg.items():M.addConstr(qs(links)<=capacity[k])
M.update();V=M.getVars();M.Params.TimeLimit=max(.1,left()-10)
def unpack(vals,bd,cert):
 res=[]
 for tag,items in lhs.items():
  give=[[i,round(vals[z.index])] for i,z in items if vals[z.index]>.5]
  for j,z in rhs[tag]:
   amount=round(vals[z.index])
   while amount:
    i,n=give[-1];q=min(n,amount);res.append([i,j,q]);give[-1][1]-=q;amount-=q
    if n==q:give.pop()
  assert not give
 audit(res,min(ub,bd),cert,'Integer hub flow, four feeder masks per path, exact projection to every contract and path')
def cb(m,w):
 if w==G.Callback.MIPSOL:unpack(m.cbGetSolution(V),m.cbGet(G.Callback.MIPSOL_OBJBND),False)
M.optimize(cb)
if M.SolCount:unpack(M.getAttr('X',V),M.ObjBound,M.Status==G.OPTIMAL)

