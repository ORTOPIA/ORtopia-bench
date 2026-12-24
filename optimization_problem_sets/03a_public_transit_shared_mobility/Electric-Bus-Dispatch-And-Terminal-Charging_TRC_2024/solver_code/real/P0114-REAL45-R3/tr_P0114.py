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

p=x['parameters'];B=x['sets']['B'];K=x['sets']['K'];W=p['W'];lam=p['lambda_b'];beta=p['beta_b'];J=x['sets']['YI'];C=len(x['sets']['Psi'])
assert p['M']>=120*len(B) and p['v']==120 and len(J)==120 and not any(p['a_k'].values()) and p['penalty_coefficients']==dict(Cd=6,Cs=12,rho1=.1,rho2=1)
assert all(0<=lam[b]<=120 for b in B)
# Only B and count pairs that pass the sorted arrival Hall bound are possible.
def slots(N):
 return sorted((120*(h-.5)/n,k,h)for n,k in zip(N,K)for h in range(1,n+1))
arr=sorted(lam.values());pairs=[]
cap=sum(min(C,sum(lam[b]+1<=i-1 for b in B))for i in J if i<=119)
for N in product(range(67),repeat=2):
 if sum(N)>len(B)or any(t<a for (t,k,h),a in zip(slots(N),arr)):continue
 dv=sum(12*max(0,p['S_k'][k]-n)+6*max(0,n-p['S_k'][k])for n,k in zip(N,K))
 pairs.append((dv-.1*cap*W,N))
pairs.sort();best=inf;D=None;bounds=[a for a,b in pairs];idx=0
def pub(done=False):
 if D:save('min',best,D,min(best,min(bounds)),done,'All route count combinations, arrival matching bound and exact charging MILP',dict(ordered_count_pairs=len(pairs),tightened=idx,slot_upper_bound=cap))
for ix,(lb,N) in enumerate(pairs):
 if lb>=best-1e-7 or left()<7:break
 H=slots(N);print('counts',N,'bound',lb,'incumbent',best,flush=True)
 m=model();m.Params.OutputFlag=0
 reach={(b,j,f):p['zeta']*((1+p['tau'])*p['mu_s'][k]if f else p['mu_d'][k])for j,(t,k,h)in enumerate(H)for b in B if t>=lam[b]for f in (1,0) if beta[b]+W*max(0,floor(t-1+1e-9)-ceil(lam[b]+2)+1)>=p['zeta']*((1+p['tau'])*p['mu_s'][k]if f else p['mu_d'][k])-1e-8}
 if any(not any(a==j for b,a,f in reach)for j in range(len(H))):bounds[ix]=inf;continue
 a=m.addVars(reach.keys(),vtype='B');y=m.addVars([(b,i)for b in B for i in J if i-1>=lam[b]+1 and i<=119],vtype='B')
 add=m.addVars(B,ub={b:100-beta[b] for b in B});g=m.addVar()
 for j in range(len(H)):m.addConstr(a.sum('*',j,'*')==1)
 for b in B:
  m.addConstr(a.sum(b,'*','*')<=1)
  m.addConstr(add[b]<=W*y.sum(b,'*'))
  m.addConstr(beta[b]+add[b]>=qs(z*a[b,j,f]for (bb,j,f),z in reach.items() if b==bb))
  m.addConstr(g>=100*a.sum(b,'*',0)-beta[b]-add[b])
  for i in J:
   if (b,i)in y:m.addConstr(y[b,i]+qs(a[b,j,f]for bb,j,f in a if bb==b and H[j][0]<i+1-1e-9)<=1)
 for i in J:m.addConstr(y.sum('*',i)<=C)
 diff=m.addVars(K)
 for k in K:
  d=p['S_k'][k]-qs(a.sum('*',j,1)for j,h in enumerate(H)if h[1]==k)
  m.addConstr(diff[k]>=d);m.addConstr(diff[k]>=-d)
 m.setObjective(12*diff.sum()+6*a.sum('*','*',0)-.1*add.sum()+g)
 solve(m,secs=240)
 idx+=1
 if m.Status==G.INFEASIBLE:bounds[ix]=inf;continue
 bounds[ix]=max(lb,m.ObjBound)
 if m.SolCount and m.ObjVal<best:
  best=m.ObjVal
  D=dict(departures=[dict(route=H[j][1],position=H[j][2],departure=H[j][0],bus=b,service=f)for b,j,f in a if a[b,j,f].X>.5],buses={b:dict(charging_slots=[i for i in J if (b,i) in y and y[b,i].X>.5],added=add[b].X,departure=next((H[j][0]for bb,j,f in a if bb==b and a[b,j,f].X>.5),120))for b in B},counts=dict(zip(K,N)),headway={k:120/n if n else 0 for k,n in zip(K,N)},charge_shortfall=g.X,omitted='Unused positions depart at 120 and are not service. All unlisted binary indicators are zero. Slots numbered from 1. Deviations use absolute differences.')
 pub()
pub(min(bounds)>=best-1e-7)

