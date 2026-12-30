from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0526-R2-PGH-EMS-MDP'
ANSWER=PROJECT/'solutions'/'real'/'P0526-R2-PGH-EMS-MDP'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0526'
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

import numpy as np, inspect, random
from numba import njit
p='P0526';

source=inspect.getsource(ch.replay.py_func).replace('def replay(', 'def partial(whichs,uses,vcount,').replace('count=len(starts)-1','count=len(whichs)').replace('for sim in range(count):','for ix in range(count):\n        sim=whichs[ix]').replace('result[sim]','result[ix]').replace('dest=force if','uses[ix,vcount[ix]]=idx;vcount[ix]+=1\n                    dest=force if')
norm=ch.norm
exec(source)
exec(inspect.getsource(ch.setup).replace('def setup','def generate').replace('    return evaluate','    return args,rep,np.asarray(d["initial"],dtype=np.int64)'))
args,rep,initial=generate(x);bits=np.array(c['policy'],np.int64)
N=len(args[-1])-1;M=len(bits)
seeds=[x['seed']+j for j in [0, 5850320, 5850321, 5850322, 5850323, 5850324]]
panels=[generate(dict(x,seed=sd))[0] for sd in seeds]
n0=N;N=n0*len(seeds)
put(R/p/'trainplan.json',dict(input=sha(INPUT),train=seeds,evaluate=[x['seed']+j for j in range(200001,200011)],initial_policy=sha(RESULT),registered_paths=n0))
def redo(ids):
 ids=np.array(ids,dtype=np.int64)
 assert np.all(ids[1:]>ids[:-1])
 u=np.full((len(ids),96),-1,np.int32);cnt=np.zeros(len(ids),np.int32)
 val=np.empty(len(ids))
 s=0
 for j in range(len(panels)):
  e=ids.searchsorted(n0*(j+1))
  if e>s:val[s:e]=partial(ids[s:e]-j*n0,u[s:e],cnt[s:e],*panels[j],bits,-1,rep,initial)[0]
  s=e
 assert cnt.max()<96
 return val,[set(arr[:n].tolist())for arr,n in zip(u,cnt)]
V,uses=redo(range(N));assert abs(V[:n0].mean()-float(rd(RESULT)['benchmark']['value']))<1.e-8
before=V.reshape(-1,n0).mean(1).copy()
who=[set()for k in bits]
for i,s in enumerate(uses):
 for j in s:who[j].add(i)
rng=random.Random(seed(5850319));t=time.time()
def change(b,row,opts):
 prev=bits[b:b+len(row)].copy();best=0;pick=None
 for opt in opts:
  if any(opt[i]!=opt[i+1] and opt[i+1]!=opt[i+2] for i in range(len(opt)-2)):continue
  ids=[b+j for j in range(len(opt))if prev[j]!=opt[j]]
  if not ids:continue
  hot=sorted(set.union(*(who[i]for i in ids)))
  if not hot:continue
  bits[b:b+len(opt)]=opt
  val,se=redo(hot)
  loss=np.bincount(np.array(hot)//n0,weights=val-V[hot],minlength=len(seeds))
  if loss[0]>1e-9 or sum(loss[1:]<=0)<4 or sum(loss[1:]<-1e-8)<2 or np.sum(loss[1:])>=-1e-7:continue
  delta=np.sum(loss)+.4*loss.std()
  if delta<best-1e-10:best=delta;pick=(opt,hot,val,se)
 bits[b:b+len(prev)]=prev
 if pick is None:return 0
 opt,hot,val,se=pick;bits[b:b+len(opt)]=opt;V[hot]=val
 for i,s in zip(hot,se):
  for j in uses[i]-s:who[j].remove(i)
  for j in s-uses[i]:who[j].add(i)
  uses[i]=s
 return 1
def check(i):
 z=test(p,ch,dict(policy=bits.tolist()),f'train{i}')
 assert z['passed']and abs(z['value']-np.mean(V[:n0]))<1e-8
 for j,sd in enumerate(seeds):
  v=ch.setup(dict(x,seed=sd))(bits.tolist())[0]
  assert len(v)==n0 and np.allclose(v,V[n0*j:n0*(j+1)],atol=1e-9,rtol=0)
 put(R/p/f'checkpoint{i}.json',dict(seeds=seeds,before=before.tolist(),after=V.reshape(-1,n0).mean(1).tolist(),solution=sha(R/p/f'train{i}.json')))
 print(i,'means',V.reshape(-1,n0).mean(1),'elapsed',round(time.time()-t,2),flush=True)
print('train',N,M,before,flush=True)
for it in range(3):
 blocks=list(range(0,M-7,8));rng.shuffle(blocks);wins=0
 for off,b in enumerate(blocks):
  row=bits[b:b+8].tolist()
  k=[0]+[i for i in range(1,8)if row[i]!=row[i-1]]+[8]
  pairs=set(zip(k,k[1:]))
  pairs.update((j,min(8,j+it+1+1))for j in range(8))
  opts=set()
  for l,r in pairs:
   for val in range(11):opts.add(tuple(row[:l]+[val]*(r-l)+row[r:]))
  wins+=change(b,row,sorted(opts))
  if off==149 and not it:check('first')
  if off%200==199:print('block',it,off,wins,round(time.time()-t,2),flush=True)
  if time.time()-t>1410:break
 check(it)
 if time.time()-t>1410:break
