from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I013'
ANSWER=PROJECT/'solutions'/'real'/'I013'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0029'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import time, tempfile, importlib.util, random, traceback, subprocess
from collections import Counter,defaultdict
R=P.cwd()
p=PID
(R/p).mkdir(exist_ok=True)
os.environ['ORTOPIA_EMPIRICAL_DIR']=str(DATA)
sys.path.insert(0,str(PROJECT/'feasibility_checker'))
spec=importlib.util.spec_from_file_location('empirical',PROJECT/'feasibility_checker/empirical.py')
ch=importlib.util.module_from_spec(spec);sys.modules[spec.name]=ch;spec.loader.exec_module(ch)
x=rd(INPUT);c=rd(RESULT)['decisions']
def put(f,d):P(f).write_text(json.dumps(d,default=lambda x:x.item()if hasattr(x,'item')else str(x),allow_nan=False)+'\n')
def test(p,ch,cand,tag):
 out=rd(RESULT);out.pop('benchmark',None);out['decisions']=cand
 f=R/p/(tag+'.json');put(f,out)
 with tempfile.TemporaryDirectory(dir=R/p)as tmp:res=ch.check(p,INPUT,f,P(tmp))
 put(R/p/(tag+'-replay.json'),res)
 return res
def seed(n):return int(os.environ.get('SEARCH_SEED',n))
import numpy as np
ind={b[0]:j for j,b in enumerate(x['bins'])}
h=np.array([ind[i[2]]for i in x['items']],np.int64);w=np.array([i[3]for i in x['items']],np.int64)
pk=w.max(axis=1);V=x['physical_capacity']
cap=np.array([g[1]for g in x['bins']],np.int64);m=len(cap);n=len(h)
bg=np.array([g[2]for g in x['bins']],np.int64);initial=np.array([g[4]for g in x['bins']],np.int64)
o=np.zeros_like(initial);np.add.at(o,h,w)
assert np.array_equal(o,initial)and np.array_equal(np.minimum(V-bg.max(1),initial.max(1)),cap)
reserve=V-bg.max(1)
assert min(reserve-cap)>=0
def certify(a,d,folder,tag,variant):
 lim=np.array([r[1]for r in d['bins']])
 loads=np.zeros((m,12),np.int64);np.add.at(loads,a,w)
 assert np.all((loads>lim[:,None]).sum(axis=1)<=1)and np.all(loads.max(1)<=reserve)
 dec=dict(x_open_bin_indices=np.unique(a).tolist(),y_unique_bin_per_item=a.tolist(),z_satisfied_window_bitmasks=((loads<=lim[:,None])@(1<<np.arange(12))).tolist())
 inp=folder/'instance.json' if variant else INPUT
 out=folder/(tag+'.json');put(out,dict(problem_id=PID,instance_id=rd(RESULT)['instance_id'],instance_sha256=sha(INPUT),decisions=dec))
 z=ch.check(p,inp,out,folder)
 assert z['passed']
 actual=float(len(np.unique(a))+sum(map(int,pk[h!=a]))/V);assert abs(actual-z['value'])<1.e-8
 report=dict(mode=folder.name,tag=tag,hosts=len(np.unique(a)),moved=int(np.count_nonzero(h!=a)),cost=actual,receipt=z,overrun_hosts=int((loads>lim[:,None]).sum()),physical_overruns=int(np.sum(loads+bg>V)),input_sha=sha(inp),solution_sha=sha(out))
 put(folder/(tag+'-receipt.json'),report)
 print('verified',folder.name,tag,actual,report['hosts'],report['moved'],report['overrun_hosts'],flush=True)
D=R/p
import gurobipy as gp
import time
rng=np.random.default_rng(seed(5852880))
folder=D;idx='start'
a=np.array(rd(RESULT)['decisions']['y_unique_bin_per_item'],np.int64)
def score(t):return len(np.unique(t))*V+int(pk[t!=h].sum())
def feasible(t):
 L=np.zeros_like(bg);np.add.at(L,t,w)
 return np.all((L>cap[:,None]).sum(axis=1)<=1)and np.all(L.max(1)<=reserve)
def solve(G,ids,env):
 H=len(G);I=len(ids);A=a[ids];W=w[ids]
 with gp.Model(env=env)as mm:
  mm.Params.Threads=1;mm.Params.TimeLimit=1.8;mm.Params.MIPGap=1.e-6;mm.Params.MIPFocus=1
  X=mm.addMVar((I,H),vtype='B');use=mm.addMVar(H,vtype='B')
  bad=mm.addMVar((12,H),vtype='B')
  old=A[:,None]==G[None,:];loads=W.T@old
  X.Start=old.astype(float);use.Start=old.any(axis=0).astype(float);bad.Start=(loads>cap[G]).astype(float)
  mm.addConstr(X.sum(axis=1)==1);mm.addConstr(X.sum(axis=0)<=I*use)
  mm.addConstr(bad.sum(axis=0)<=use)
  mm.addConstr(W.astype(float).T@X<=cap[G]*use+(reserve[G]-cap[G])*bad)
  mm.setObjective(V*use.sum()-((pk[ids,None]*(h[ids,None]==G))*X).sum())
  mm.optimize()
  if not mm.SolCount:return None
  t=a.copy();t[ids]=G[X.X.argmax(axis=1)]
  return t
def choose(i):
 used=np.unique(a)
 moved=np.where(a!=h)[0]
 mid=moved[np.isin(h[moved],used)]
 if i%2==0:
  L=np.zeros_like(bg);np.add.at(L,a,w);space=(12*cap[used]-L[used].sum(axis=1))
  first=rng.choice(used[np.argsort(space)[-380:]],size=2,replace=False)
 elif len(mid)>0:
  i0=rng.choice(mid,p=(pk[mid]**0.4)/(pk[mid]**0.4).sum());first=[h[i0],a[i0]]
 else:first=rng.choice(used,size=2,replace=False)
 selected=set(map(int,first))
 while len(selected)<8:
  js=list(selected);cand=np.where((a!=h)&(np.isin(h,js)^np.isin(a,js)))[0]
  cand=cand[np.isin(h[cand],used)]
  if len(cand):
   cand=rng.choice(cand,p=pk[cand]/pk[cand].sum());selected.update([int(h[cand]),int(a[cand])])
  else:selected.add(int(rng.choice(used)))
 G=np.array(sorted(selected));return G,np.where(np.isin(a,G))[0]
with gp.Env(empty=True)as env:
 env.setParam('OutputFlag',0);env.start()
 base=best=score(a);last=best;start=time.time()
 for i in range(1260):
  if time.time()-start>1330:break
  G,ids=choose(i)
  if len(ids)>240:continue
  b=solve(G,ids,env)
  if b is not None and score(b)<best and feasible(b):
   a=b;best=score(a);print('better',i,best/V,round(time.time()-start,2),flush=True)
  if best<last and (i%18==0 or last==base or last-best>V/2):
   certify(a,x,folder,f'refine{i}',False);last=best
 if best<last:certify(a,x,folder,'group_end',False)
 print('finished',best/V,flush=True)
