from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0215-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0215-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0215'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

"""Exact discrete enumeration with full LP routing and independently re-priced dual lower bounds."""
import json,os,hashlib,itertools,math
from pathlib import Path as P
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import runpy
from fractions import Fraction as F
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,d):P(n).write_text(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n')
r=DATA
x=json.load(INPUT.open());assert x['T']==24 and x['TR']==x['beta1']==1 and F(x['beta2'])==F(1,24)
assert all((x['first_production'][t]<=s)==(t<=x['last_delivery'][s]) for s in range(24) for t in range(s,24))
CAP=72;Q=3*24*3*4*3*2
def program(idx):return [v[g] for v,g in zip(x['programs'],idx)]
def gross(idx):return sum(v['value_cents'] for v in program(idx))
def loop(idx):
 for i,p in enumerate(program(idx)):
  for j,(s,g,b,*attrs) in enumerate(p['lots']):
   arcs=[]
   for u,port in enumerate(x['ports']):
    for t in range(s,x['last_delivery'][s]+1):
     for k,pairs in enumerate(port['products'][g]):
      row=u*24+t
      quality=((row*3+g)*4+k)*6
      coeff=[z for a,(l,h) in zip(attrs,pairs) for z in (l-a,a-h)]
      arcs.append(([i,j,u,k,t],row,quality,coeff))
   yield b,arcs
def solve(idx,wt):
 rows=[];cols=[];vals=[];picks=[];supply=[];assign=[]
 for a,(b,arcs) in enumerate(loop(idx)):
  supply.append(b)
  for key,c,off,v in arcs:
   k=len(picks);picks.append(key);assign.append(a)
   rows.extend([c]+list(range(CAP+off,CAP+off+6)));cols.extend([k]*7);vals.extend([1]+v)
 F0=len(picks)
 eq=sp.csc_matrix((np.ones(F0),(assign,np.arange(F0))),shape=(len(supply),F0+Q))
 rows.extend(range(CAP,CAP+Q));cols.extend(range(F0,F0+Q));vals.extend([-1]*Q)
 uv=sp.csc_matrix((vals,(rows,cols)),shape=(CAP+Q,F0+Q))
 h=np.array([v['capacity'] for v in x['ports'] for _ in range(24)]+[0]*Q)
 penalties=np.tile(np.repeat(wt,2),Q//6)
 z=linprog(np.r_[np.zeros(F0),penalties],A_eq=eq,b_eq=supply,A_ub=uv,b_ub=h,method='highs',options={'threads':1,'time_limit':60,'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8})
 assert z.success,z.message
 # Project LP marginals onto the legal dual domain and round to rational coefficients.
 K=10**9
 dual=[max(0,round(float(-v)*K)) for v in z.ineqlin.marginals]
 for j in range(Q):dual[CAP+j]=min(dual[CAP+j],int(F(str(wt[(j%6)//2]))*K))
 lb=-sum(dual[i]*int(h[i]) for i in range(CAP))
 for b,arcs in loop(idx):
  lb+=b*min(dual[c]+sum(dual[CAP+off+n]*w for n,w in enumerate(v)) for key,c,off,v in arcs)
 flow=[a+[float(q)] for a,q in zip(picks,z.x) if q>1e-9]
 return dict(lb=lb/K-gross(idx),lower_penalty_nanos=lb,upper=z.fun-gross(idx),deviations=int(np.sum(z.x[F0:]>1e-6)),active_plant_months=int(np.sum(z.slack[:CAP]<1e-5)),route_columns=F0),dual,flow
def recover(weights,export):
 win=math.inf;best=None;proof=[];feas=None;prices={}
 for idx in sorted(itertools.product(range(2),repeat=5),key=gross,reverse=True):
  lb=-gross(idx)
  if lb>=win:
   proof.append(dict(plans=idx,lb=lb));continue
  a,dual,flow=solve(idx,weights)
  proof.append(dict(plans=idx,**a))
  if export:prices[''.join(map(str,idx))]=dual
  if a['upper']<win:
   best=idx;win=a['upper'];feas=flow;summary=a
 lower=min(row['lb'] for row in proof)
 if export:
  save('prices.json',prices);save('enumeration.json',proof)
 return dict(plans=best,lp_solved=len(prices) if export else sum('upper' in q for q in proof),lower=lower/100,upper=win/100,quality_penalty_cents=win+gross(best),nonzero_deviation_terms=summary['deviations'],active_plant_months=summary['active_plant_months']),feas
primary,flow=recover(x['lambda_cents'],True)
plan=primary['plans']
decision=dict(plan_indices=plan,flows=flow,unit='short tons per month')
save('solution.json',dict(problem_id='P0215',instance_sha256=sha(INPUT),decisions=decision))
res=runpy.run_path(str(PROJECT/'feasibility_checker/empirical.py'))['check']('P0215',INPUT,P('solution.json'),P('.'))
assert res['passed'] and abs(res['value']-primary['upper'])<.01,res
print(primary,res,flush=True)
variants=[]
for weights in json.load((HERE/'calibration.json').open())['by_year']+[[5,10,3]]:
 wt=[round(abs(z),3) for z in weights];out,_=recover(wt,False);variants.append((wt,out))
 print('sensitivity',wt,out,flush=True)
totallots=sum(len(q['lots']) for v in x['programs'] for q in v)
full=sum(12*(x['last_delivery'][q[0]]-q[0]+1) for v in x['programs'] for p in v for q in p['lots'])
lb=primary['lower']-.01;ub=max(primary['upper'],res['value'])+.01
assert lb<=ub
report=dict(model=sha(PROJECT/'mathematical_model.tex'),input=sha(INPUT),solution=sha(P('solution.json')),evidence=sha((HERE/'calibration.json')),dual=sha(P('prices.json')),enumeration=sha(P('enumeration.json')),solution_check=res,results=primary,lower_bound=lb,upper_bound=ub,gap_percent=100*(ub-lb)/abs(ub),all_plans=32,total_lots=totallots,full_active_lot_route_columns=full,sensitivity=variants,scope='Fractional grade split and nominal granularity differentials are unverified. No measured contract limits. Cost regressions allow sensitivity tests, not causal marginal penalties.')
save('certificate.json',report)
