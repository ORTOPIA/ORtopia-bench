from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0152-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0152-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0152'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Three-trip physical schedule and full-demand enumeration bound."""
from pathlib import Path as P
import itertools,os,runpy,json,math,hashlib
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import Bounds, LinearConstraint, milp,linprog
r=DATA
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):P(n).write_text(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n')
x=json.load(INPUT.open());L=[0]+x['s'];b=[0]+x['b_seconds'];t=x['travel_seconds']
n=len(x['s']);K=x['K'];Pmax=x['pi_max'];T=x['T_max_min']*60
assert (n,K,Pmax,T)==(36,4,3,12300)
assert sum(L)==K*Pmax*x['seats']==60 and L.count(1)==K*Pmax and L.count(2)==24
fixed,trip,w,price,cp=map(float,x['lambda_']);rate=float(x['theta_kwh_per_min']);bat=float(x['battery_kwh'])
usable=bat*(float(x['soc_up'])-float(x['soc_lo']))
def pattern(p):
 elapsed=0;offset=[];loads=[];e=0
 current=0
 for i,j in zip((0,)+p,p+(0,)):
  sec=t[i][j]
  loads.append(current)
  elapsed+=sec
  e+=sec/3600*(float(x['alpha_kw_per_kg'])*(x['mass_empty_with_attendant_kg']+current*x['passenger_kg'])+float(x['beta_kw']))
  if j:offset.append(b[j]-elapsed);current+=L[j]
 return elapsed,offset,loads,e
def columns():
 single=[i for i in range(n+1) if L[i]==1];double=[i for i in range(n+1) if L[i]==2]
 for a in single:
  for d in itertools.combinations(double,2):
   for p in itertools.permutations((a,)+d):
    elapsed,offset,loads,e=pattern(p)
    if elapsed>T or e>usable:continue
    med=sorted(u for i,f in zip(p,offset) for u in [f]*L[i])[2]
    for h in range(Pmax):
     d0=max(0,min(med,T*(h+1)-elapsed))
     obj=price*elapsed/60+w*sum(L[i]*abs(d0-a) for a,i in zip(offset,p))/60
     yield (h,p,d0,elapsed,offset,e,obj)
C=list(columns());row=[];col=[]
for k,(h,p,*_) in enumerate(C):
 row.extend([n+h]+[q-1 for q in p]);col.extend([k]*4)
A=csc_matrix((np.ones(len(row)),(row,col)),shape=(n+3,len(C)))
rhs=np.array([1]*n+[4]*3)
def relaxation(mu=0):
 # Dualize total charging requirement with a multiplier in [0,cp], costs in minutes.
 cost=np.array([c[-1]+mu*c[5]/rate for c in C])
 off=K*fixed+K*Pmax*trip-mu*K*usable/rate
 lp=linprog(cost,A_eq=A,b_eq=rhs,options={'threads':1});assert lp.success
 pi=lp.eqlin.marginals;rc=cost-A.T@pi
 assert rc.min()>=-1e-5
 return off+float(pi@rhs),rc,pi,cost,off
if __name__=='__main__':
 for mu in (0,1,2):
  val,rc,pi,cost,off=relaxation(mu)
  # Dominated route orders can be discarded in the independent route relaxation only.
  best={}
  for i,c in enumerate(C):
   key=(c[0],tuple(sorted(c[1])))
   if key not in best or cost[i]<cost[best[key]]:best[key]=i
  ids=list(best.values())
  z=milp(cost[ids],integrality=np.ones(len(ids)),bounds=Bounds(0,1),constraints=LinearConstraint(A[:,ids],rhs,rhs),options={'mip_rel_gap':0,'threads':1,'time_limit':45})
  assert z.success,z.message
  selected=[k for k,u in zip(ids,z.x) if u>.5]
  print('master',mu,len(C),val,off+z.fun,[(q,int(sum(rc<q))) for q in (1,10,25,50,100,200,500)])
  rows=sorted((C[k][0],round(C[k][2]/60,2),C[k][1],round(C[k][3]/60,2),round(C[k][5],2),round(C[k][-1],2)) for k in selected)
  if mu==2:print(rows)
  save('master%d.json'%mu,dict(mu=mu,lp=val,milp=off+z.fun,pi=list(pi),selected=selected))
