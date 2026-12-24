from api import *
import numpy as np, gurobipy as gp,functools,statistics
from gurobipy import GRB as G,quicksum as qs
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from fractions import Fraction as F

# LP aggregation is exact by common row code, calendar day, and continuous allocations.
s=gzip.decompress((CASE/x['roster_file']).read_bytes());groups=x['groups']
pop={(q,d):int(n) for d in range(365)for q,n in Counter(s[d::365]).items()}
assert sum(pop.values())==x['roster'] and len(pop)==10950
members=[[] for _ in x['policy']]
tags=defaultdict(list)
for k,g in enumerate(x['policy']):
 for q in g.get('roster_codes',[]):tags[q].append(k)
 if 'zero_based_calendar_day' in g:assert k==g['zero_based_calendar_day']+11
for t in pop:
 for k in tags[t[0]]+[t[1]+11]:members[k].append(t)
jmax=x['J'];m=model();m.Params.Method=1
quote={int(q):[float(F(val)) for val in g['benefit']] for q,g in groups.items()}
cost={int(q):g['resource']for q,g in groups.items()}
impact={int(q):g['impact']for q,g in groups.items()}
ub=sum(c*max(0,max(quote[q])) for (q,d),c in pop.items())
def evaluate(z,b,optimal):
 exposures=[];impacts=[];resid=0
 for t,w in z.items():resid=max(resid,sum(w)-1,-min(w))
 for k,arr in enumerate(members):
  g=x['policy'][k];N=sum(pop[t]for t in arr);assert N==g['size']
  em=[sum(pop[t]*z[t][j]for t in arr)for j in range(3)]
  for (l,h),v0 in zip(g['exposure'],em):resid=max(resid,l-v0,v0-h)
  exposures.append(np.array(em)/N)
  use=sum(pop[t]*sum(aa*bb for aa,bb in zip(cost[t[0]],z[t]))for t in arr)
  resid=max(resid,g['budget'][0]-use,use-g['budget'][1])
  impacts.append(sum(pop[t]*sum(aa*bb for aa,bb in zip(impact[t[0]],z[t]))for t in arr)/N)
 resid=max(resid,max(impacts)-min(impacts)-x['gap_impact'],max(np.ptp(exposures,axis=0))-x['gap_exposure'])
 assert resid<1e-5,resid
 value=math.fsum(pop[t]*sum(u*v for u,v in zip(quote[t[0]],z[t]))for t in pop)
 save('max',value,dict(intensities=[[q,d,z[q,d]]for q,d in sorted(z)]),max(value,b),optimal,'Full group-day LP with pairwise differences through min and max',dict(rows=x['roster'],types=len(pop),residual=resid))
evaluate({t:[.16]*3 for t in pop},ub,False)
a={}
for t,n in pop.items():
 a[t]=[m.addVar(ub=n,obj=quote[t[0]][j]*10000)for j in range(3)]
 m.addConstr(qs(a[t])<=n)
assert x['lambda_exposure']==x['gamma_impact']==1
lo=m.addVars(4)
for k,arr in enumerate(members):
 g=x['policy'][k];N=g['size']
 for j in range(3):
  total=qs(a[t][j]for t in arr)
  l,h=g['exposure'][j];m.addConstr(total<=h);m.addConstr(total>=l)
  m.addConstr(total>=N*lo[j]);m.addConstr(total<=N*(lo[j]+x['gap_exposure']))
 c=qs(a[t][j]*cost[t[0]][j] for t in arr for j in range(3))
 m.addConstr(c<=g['budget'][1]);m.addConstr(c>=g['budget'][0])
 u=qs(a[t][j]*impact[t[0]][j]for t in arr for j in range(3))
 m.addConstr(u>=N*lo[3]);m.addConstr(u<=N*(lo[3]+x['gap_impact']))
m.ModelSense=-1;m.Params.FeasibilityTol=1e-9;m.Params.OptimalityTol=1e-9
m.Params.TimeLimit=max(.1,left()-6);m.optimize()
if m.Status==G.OPTIMAL:
 z={t:[v.X/pop[t] for v in a[t]]for t in a}
 evaluate(z,m.ObjVal/10000,True)

