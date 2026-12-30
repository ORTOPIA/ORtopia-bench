from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'I015'
ANSWER=PROJECT/'solutions'/'real'/'I015'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0082'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

import time, tempfile, importlib.util, random, traceback, subprocess
from collections import Counter,defaultdict
R=P.cwd()
p=PID
(R/p).mkdir(exist_ok=True)
TABLES=P(os.environ.setdefault('ORTOPIA_EMPIRICAL_DIR',str(DATA)))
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

from copy import deepcopy
import base64,numpy as np,numba as nb
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
p='P0082';pack=rd(RESULT);d=pack['decisions'];changes={s:(u,v)for s,u,v in d['allocation']};days=sorted(x['days'])
D=np.dtype([('t','<i8'),('id','<u8'),('s','<u4'),('eff','<u4'),('b','<u4'),('f','u1')])
daily=[];common=None;mins={}
for day in days:
 arr=np.loadtxt((TABLES/"instance.json").with_name(day+'.opening.tsv'),skiprows=1,dtype=np.int64)
 arr=np.vstack([np.zeros(4,np.int64),arr])
 assert np.all(np.diff(arr[:,0])>0)
 av=dict(np.loadtxt((TABLES/"instance.json").with_name(day+'.opening-docks.tsv'),skiprows=1,dtype=np.int64))
 common=set(av)if common is None else common&set(av)
 for sid,t,u,v in arr[1:]:
  l=mins.get(sid,(1e8,1e8,1e8));mins[sid]=(min(l[0],t),min(l[1],u),min(l[2],av[sid],v-t-u))
 daily.append(arr)
common=sorted(common);spos={s:i for i,s in enumerate(common)}
bounds=np.array([mins[s]for s in common])
def load(day,arr):
 dat=np.fromfile((TABLES/"instance.json").with_name(day+'.events'),dtype=D)
 f=dat['f'];ids=dat['id'].astype('int64')
 assert ids.max()<=len(dat)
 st=np.searchsorted(arr[:,0],dat['s']);assert np.all(arr[st,0]==dat['s'])
 mask=(f&1)>0
 linked=mask & (f&8==0)
 dep=np.full(len(dat)+1,-1,np.int64)
 dep[ids[~mask]]=np.where(~mask)[0]
 link=np.full(len(dat),-1,np.int64)
 link[linked]=dep[ids[linked]]
 assert np.all(link[linked]>=0)
 # Keep original record order inside each station and time batch
 order=np.lexsort((st,dat['t']))
 t=dat['t'][order];s=st[order]
 first=np.r_[0,np.nonzero((t[1:]!=t[:-1])|(s[1:]!=s[:-1]))[0]+1,len(t)]
 return st,dat['eff'].astype('int64'),f.copy(),link,order,first
@nb.njit
def simulate(data,init,deltas):
 stat,eff,f,link,order,first=data
 bits=np.zeros(len(f),np.uint8)
 m,r,_=deltas.shape
 v=deltas.copy()
 for i in range(m):
  for j in range(r):v[i,j,:]+=init[i,:]
 count=np.zeros(4,np.int64);choice=np.zeros(4,np.int64)
 loss=np.zeros((m,r,2),np.int64)
 pre=np.zeros((m,2),np.int64);peak=np.zeros_like(pre)
 closed=0
 for k in range(len(first)-1):
  start=first[k];end=first[k+1]
  i=stat[order[start]];cap=eff[order[start]];count[:]=0
  for w in range(start,end):
   ix=order[w];z=f[ix];b=(z>>1)&1;ret=z&1
   if z&4:
    if not ret:
     pre[i,b]+=1
     peak[i,b]=max(peak[i,b],pre[i,b])
    if link[ix]==-1 or bits[link[ix]]:count[b+ret*2]+=1
   elif not ret or z&8:closed+=1
  for j in range(r-1,-1,-1):
   a=v[i,j,0];b=v[i,j,1];room=max(0,cap-a-b)
   choice[0]=count[0] if a>=count[0] else 0
   choice[1]=count[1] if b>=count[1] else 0
   choice[2]=count[2] if room>=count[2] else 0
   choice[3]=count[3] if room-choice[2]>=count[3] else 0
   v[i,j,0]+=choice[2]-choice[0];v[i,j,1]+=choice[3]-choice[1]
   loss[i,j,0]+=count[0]+count[1]-choice[0]-choice[1]
   loss[i,j,1]+=count[2]+count[3]-choice[2]-choice[3]
  for w in range(start,end):
   ix=order[w];z=f[ix];b=(z>>1)&1;ret=z&1
   if z&4:
    if ret:pre[i,b]-=1
    if link[ix]==-1 or bits[link[ix]]:bits[ix]=choice[b+ret*2]>0
 denied=0;held=0
 for i in range(len(f)):
  if not bits[i]:
   if not f[i]&1:denied+=1
   elif link[i]==-1 or bits[link[i]]:held+=1
 return bits,loss,peak,closed,denied,held
def solve(changes,train=True,verbose=True):
 choices=[(0,0)]+([(u,v)for u in range(-2,3)for v in range(-2,3)if (u,v)!=(0,0)]if train else [])
 r=len(choices);M=len(common)
 cost=np.zeros((M,r,2),np.int64)
 vals=np.array([changes.get(s,(0,0))for s in common])[:,None,:]+np.array(choices)[None,:,:]
 valid=np.all(vals>=-bounds[:,None,:2],axis=-1)&(vals.sum(axis=2)<=bounds[:,None,2])
 losses=np.zeros(3,np.int64);out={};fixed=0;streq=[]
 for ind,(day,arr) in enumerate(zip(days,daily)):
  ii=np.searchsorted(arr[:,0],common)
  assert np.all(arr[ii,0]==common)
  init=arr[:,1:3].copy();init[ii]+=vals[:,0]
  dl=np.zeros((len(arr),r,2),np.int64);dl[ii]=np.where(valid[:,:,None],np.array(choices)[None,:,:],0)
  bits,expense,peak,closed,denied,held=simulate(load(day,arr),init,dl)
  req=peak-arr[:,1:3]
  streq.append(req[ii])
  fixed+=closed+np.maximum(0,req).sum()-np.maximum(0,req[ii]).sum()
  out[day]=base64.b64encode(np.packbits(bits,bitorder='little')).decode()
  losses+=[denied+held,denied,held]
  cost+=expense[ii]-expense[ii,:1]
  if ind in (0,24,48,72,85) and verbose:print(ind,losses,day,out[day]==d['actions'][day],flush=True)
 return dict(allocation=[[int(s),int(u),int(v)]for s,(u,v)in sorted(changes.items())if u or v],actions=out),losses.tolist(),(vals,valid,cost),np.asarray(streq),int(fixed)


def allocation(vals,valid,cost,w=1):
 i,j=np.nonzero(valid)
 n=len(i);s=len(common);k=np.arange(n)
 G=coo_matrix((np.ones(n),(i,k)),shape=(s,n)).tocsc()
 score=cost[i,j,0]*w+cost[i,j,1]+np.random.default_rng(seed(1007700)).uniform(0,7,size=len(i))
 assert np.all(valid[:,0])
 t=milp(score,bounds=Bounds(0,1),integrality=np.ones(n),constraints=[LinearConstraint(G,1,1),LinearConstraint(vals[i,j].T,0,0),LinearConstraint(np.maximum(vals[i,j],0).sum(axis=1),-np.inf,3391)],options={'mip_rel_gap':0,'time_limit':20,'threads':1})
 assert t.x is not None
 u=t.x>.5
 print(t.fun,t.message,flush=True)
 assert np.array_equal(i[u],np.arange(s))
 return {int(site):v.tolist()for site,v in zip(common,vals[i[u],j[u]])if v.any()}
import heapq,time,multiprocessing as mp
@nb.njit
def exact_changes(data,init,deltas):
 stat,eff,f,link,order,first=data
 nbatch=len(first)-1;M=len(init)
 incoming=np.zeros((nbatch,4),np.int32);served=np.zeros_like(incoming)
 first_id=np.full(M,-1,np.int64)
 later=np.full(nbatch,-1,np.int64)
 dest=np.full(len(f),-1,np.int64)
 v=init.copy()
 pre=np.zeros((nbatch,2),np.int64)
 bits=np.zeros(len(f),np.uint8)
 for k in range(nbatch-1,-1,-1):
  site=stat[order[first[k]]]
  later[k]=first_id[site];first_id[site]=k
  for j in range(first[k],first[k+1]):
   ix=order[j]
   if link[ix]!=-1 and (f[ix]&4):dest[link[ix]]=k
 for k in range(nbatch):
  at=order[first[k]];site=stat[at]
  a=v[site,0];b=v[site,1];pre[k,0]=a;pre[k,1]=b
  for j in range(first[k],first[k+1]):
   ix=order[j];z=f[ix]
   if (z&4) and (link[ix]==-1 or bits[link[ix]]):
    incoming[k,((z>>1)&1)+2*(z&1)]+=1
  room=max(0,eff[at]-a-b)
  served[k,0]=incoming[k,0] if a>=incoming[k,0] else 0
  served[k,1]=incoming[k,1] if b>=incoming[k,1] else 0
  served[k,2]=incoming[k,2] if room>=incoming[k,2] else 0
  served[k,3]=incoming[k,3] if room-served[k,2]>=incoming[k,3] else 0
  v[site,0]+=served[k,2]-served[k,0];v[site,1]+=served[k,3]-served[k,1]
  for j in range(first[k],first[k+1]):
   ix=order[j];z=f[ix]
   if (z&4) and (link[ix]==-1 or bits[link[ix]]):
    bits[ix]=served[k,((z>>1)&1)+2*(z&1)]>0
 scratch=np.zeros((nbatch,4),np.int64)
 flag=np.zeros(nbatch,np.uint8)
 cost=np.zeros((M,deltas.shape[1]),np.int64);cnt=0
 for i in range(M):
  j0=first_id[i]
  if j0==-1:continue
  for col in range(1,deltas.shape[1]):
   x,y=deltas[i,col,0],deltas[i,col,1]
   if x==0 and y==0:continue
   heap=[j0];flag[j0]=1
   scratch[j0,0]=x;scratch[j0,1]=y
   impact=0
   while len(heap)>0:
    k=heapq.heappop(heap);flag[k]=0;cnt+=1
    at=order[first[k]]
    a=pre[k,0]+scratch[k,0];b=pre[k,1]+scratch[k,1]
    assert min(a,b)>=0
    r0=incoming[k,2]+scratch[k,2];r1=incoming[k,3]+scratch[k,3]
    assert min(r0,r1)>=0
    room=max(0,eff[at]-a-b)
    d0=(incoming[k,0] if a>=incoming[k,0] else 0)-served[k,0]
    d1=(incoming[k,1] if b>=incoming[k,1] else 0)-served[k,1]
    t0=r0 if room>=r0 else 0;t1=r1 if room-t0>=r1 else 0
    e0=t0-served[k,2];e1=t1-served[k,3]
    impact-=e0+e1
    u=scratch[k,0]+e0-d0;w=scratch[k,1]+e1-d1
    scratch[k,:]=0
    if d0!=0 or d1!=0:
     for j in range(first[k],first[k+1]):
      ix=order[j];z=f[ix];h=(z>>1)&1
      if z&1 or not(z&4):continue
      q=d1 if h==1 else d0
      if not q:continue
      step=1 if q>0 else -1
      if z&16:impact-=step
      elif dest[ix]>=0:
       r=dest[ix];assert r>k
       scratch[r,2+h]+=step
       if not flag[r]:
        heapq.heappush(heap,r);flag[r]=1
    nxt=later[k]
    if (u or w)and nxt>=0:
     scratch[nxt,0]+=u;scratch[nxt,1]+=w
     if not flag[nxt]:
      heapq.heappush(heap,nxt);flag[nxt]=1
   cost[i,col]=impact
 return cost,cnt,bits
def go(job):
 t,seed,dl=job;day=days[t];arr=daily[t]
 loc=np.searchsorted(arr[:,0],common)
 init=arr[:,1:3].copy();init[loc]+=seed
 motion=np.zeros((len(arr),dl.shape[1],2),np.int64);motion[loc]=dl
 data=load(day,arr)
 cost,cnt,bits=exact_changes(data,init,motion)
 encoded=base64.b64encode(np.packbits(bits,bitorder='little')).decode()
 f=data[2];loss=int(np.sum((f&1)==0)+np.sum((f&8)>0)-bits[((f&1)>0)|((f&16)>0)].sum())
 return cost[loc],cnt,encoded,loss
def cycle(prior,radius):
 step=np.array([(0,0)]+[(u,v)for u in range(-radius,radius+1)for v in range(-radius,radius+1)if u or v])
 seed=np.array([prior.get(s,(0,0))for s in common])
 vals=seed[:,None,:]+step[None,:,:]
 val=np.all(vals>=-bounds[:,None,:2],axis=-1)&(vals.sum(axis=2)<=bounds[:,None,2])
 dl=np.where(val[:,:,None],step[None,:,:],0)
 jobs=[(t,seed,dl)for t in range(len(days))]
 first=go(jobs[0])
 results=[first]+list(map(go,jobs[1:]))
 loss=sum(z[3]for z in results);cnt=sum(z[1]for z in results)
 cost=sum(z[0]for z in results)
 if radius:
  new=allocation(vals,val,np.stack((cost,np.abs(step).sum(axis=1)[None,:]+0*cost),axis=-1),w=100)
 else:new={}
 return dict(allocation=[[int(s),int(u),int(v)]for s,(u,v) in sorted(prior.items())if u or v],actions={day:z[2]for day,z in zip(days,results)}),loss,cnt,new

alloc=changes
best=round(rd(RESULT)['benchmark']['value']*len(days))
for i,radius in enumerate([[2,3,1,2,1,0],[1,4,2,1,0],[3,1,1,3,0]][seed(1007700)%3]):
 out,loss,cnt,alloc=cycle(alloc,radius)
 print(radius,loss,cnt,flush=True)
 if loss<best:
  receipt=test(p,ch,out,'candidate'+str(i))
  assert receipt['passed'] and abs(receipt['value']*len(days)-loss)<1.e-5
  best=loss
