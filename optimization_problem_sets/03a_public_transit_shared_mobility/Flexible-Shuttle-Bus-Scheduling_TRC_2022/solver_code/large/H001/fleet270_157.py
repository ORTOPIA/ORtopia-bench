import os
for key in ['OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[key]='1'
import numpy as np, time,json,types,base64,io
from pathlib import Path
from scipy.optimize import linear_sum_assignment
from numba import njit
from shuttle270_81 import P,B,S,K,H,INF,add,eval_bus,run,assign_runs,anneal
api=types.ModuleType('api')
exec(Path('../src/hard/shuttle270.py').read_text(encoding='utf-8').replace('from core import csc_model',''),vars(api))
d=json.loads(Path('inputs31/P0270-large/instance.json').read_bytes())
a=dict(np.load('inputs31/P0270-large/data.npz'))
n='P0270-large'
start=np.zeros(H,np.int32);start[::K]=a['current']
st=a['state'];dist=a['distance'];fast=dist[None,:]/a['fast'][:,None];slow=dist[None,:]/a['slow'][:,None]
first=np.where(st==0,np.maximum(18.,a['prev_end']+2.4),np.where(st==1,a['previous'],18.+a['remaining']/a['fast']))
late=np.where(st==2,18.+a['remaining']/a['slow'],first)
meta=(a['org'],a['dest'],a['size'],a['want'],start,a['capacity'],a['fare'],fast,slow,first,late,st)
groups=np.arange(len(a['org']));prior=np.r_[np.full(P,-1,np.int64),a['old_bus']*K]
adjust=.85*(2*a['size'][:P]@a['want']+a['size'][P:]@a['historical'])
rng=np.random.default_rng(27071)
order=(a['want']-np.r_[0.,dist.cumsum()][a['org'][:P]]).argsort()
arrival=a['want']-np.r_[0.,dist.cumsum()][a['org'][:P]]
proximity=abs(arrival[:,None]-arrival[None,:])+.08*abs(a['org'][:P,None]-a['org'][None,:P])
neigh=np.argsort(proximity,axis=1)[:,1:301].copy()

seed=dict(np.load('theory157/seed270_157.npz'))
assert api.verify(d,a,seed)['passed']
best=api.verify(d,a,seed)['objective']
prior=seed['trip'].copy()
for f in sorted(Path('.').glob('bundles270_157_*.json'))[:1]:
 sol=dict(np.load(io.BytesIO(base64.b64decode(json.loads(f.read_bytes())['npz_base64']))))
 v=api.verify(d,a,sol)
 if v['passed'] and v['objective']<best:best=v['objective'];prior=sol['trip'].copy()

print('seed',best,flush=True)
def accept(trip,it):
 global best,prior
 trip,A,D,val=run(meta,trip,order,0,157,0.)
 if val-adjust>=best-1.e-7:return val-adjust
 sol=dict(trip=trip,group=groups,active=(np.bincount(trip,minlength=H)>0).astype(int),arrive=A,depart=D,
      pickup=np.r_[A[trip[:P],a['org'][:P]],a['historical']],drop=A[trip,a['dest']],binary_error=np.zeros(1))
 v=api.verify(d,a,sol)
 assert v['passed'] and abs(v['objective']-(val-adjust))<1.e-5,(v,val-adjust)
 best=v['objective'];prior=trip.copy()
 buf=io.BytesIO();np.savez_compressed(buf,**sol)
 path=Path('fleet270_157_'+str(int(best*100000))+'.json')
 path.write_text(json.dumps(dict(npz_base64=base64.b64encode(buf.getvalue()).decode())))
 print('best',it,best,path.name,flush=True)
 return best
@njit
def graph(meta,tr,selected,buses):
 org,dest,size,request,start,cap,rate,lo,hi,base,old,typ=meta
 n=len(buses)
 on=np.zeros((H,S),np.int32);off=on.copy();want=np.zeros((H,S));count=np.zeros(H,np.int32)
 A=np.zeros((H,S));D=A.copy()
 assign=tr.copy();omit=np.zeros(len(assign),np.uint8)
 for j in range(n):
  for i in selected[j]:
   if i>=0:omit[i]=1
   else:break
 for p in range(len(assign)):
  if not omit[p]:add(p,assign[p],on,off,want,count,assign,meta)
 val=np.full((n,n),INF);besth=np.full((n,n),-1,np.int32)
 for row in range(n):
  b=buses[row]
  empty=eval_bus(b,on,off,want,count,meta,A,D,False)
  for col in range(n):
   ids=selected[col]
   if ids[0]<0:val[row,col]=empty;continue
   for h in range(b*K,b*K+K):
    if h%3 and count[h-1]==0:break
    orig=want[h].copy()
    valid=True;m=0
    for p in ids:
     if p<0:break
     o=org[p];z=dest[p];s=size[p]
     if o<start[h]:valid=False;break
     want[h,o]=max(want[h,o],request[p]);on[h,o]+=s;off[h,z]+=s;count[h]+=1;m+=1
    if valid:
     fee=eval_bus(b,on,off,want,count,meta,A,D,False)
     if fee<val[row,col]:val[row,col]=fee;besth[row,col]=h
    want[h]=orig
    for p in ids[:m]:
     on[h,org[p]]-=size[p];off[h,dest[p]]-=size[p];count[h]-=1
 return val,besth
def optimize(seconds):
 end=time.time()+seconds
 live=prior.copy();cost=best
 rng=np.random.default_rng(127157)
 for it in range(30000):
  if time.time()>=end:break
  if it%100==0:live=prior.copy();cost=best
  if it%15==1:
   tmp=assign_runs(meta,live.copy(),int(rng.integers(3)))
   tmp,A,D,val=run(meta,tmp,order,1,157,0.)
   if val-adjust<cost:cost=accept(tmp,it);live=tmp
  bs=np.arange(B)
  n=np.bincount(live[:P],minlength=H)
  ids=np.arange(P);o=a['org'][:P];z=a['dest'][:P];h=live[:P]//3
  op=it%12
  preference=np.zeros(H)
  if op<=2:preference[op::3]=2
  if op<=6:
   pref=(rng.random(H)+preference).reshape(-1,3)
   slot=(pref*(n>0).reshape(-1,3)).argmax(1)
   keep=(live[:P]%3)==slot[h]
  else:
   target=rng.uniform(8,54)
   key=np.abs(target-arrival)+rng.uniform(0,3,P)
   idx=np.argsort(key)
   _,first=np.unique(h[idx],return_index=True)
   choose=np.full(B,-1)
   choose[h[idx[first]]]=idx[first]
   keep=live[:P]==live[choose[h]]
  if op in (3,7,8):
   threshold=rng.integers(0,11)
   keep&=o>=threshold
  if op in (4,9):keep&=o<=rng.integers(1,11)
  if op in (5,10):
   st=rng.integers(11);keep&=(abs(o-st)<=rng.integers(1,4))
  if op==11:keep&=rng.random(P)<rng.uniform(.22,.8)
  ii=ids[keep];ii=ii[np.argsort(h[ii])]
  ct=np.bincount(h[ii],minlength=B)
  first=np.repeat(np.r_[0,np.cumsum(ct)[:-1]],ct)
  bundle=np.full((B,64),-1,np.int64);bundle[h[ii],np.arange(len(ii))-first]=ii
  M,T=graph(meta,live,bundle,bs)
  heat=0. if it<25 else (.2+.65*rng.random())*(1.-(it%100)/100.)**2
  noise=rng.normal(size=M.shape)*heat;noise[:,ct==0]=0
  r,j=linear_sum_assignment(M+noise)
  diff=(M[r,j]-M[r,r]).sum()
  if diff>1e-7 and (not heat or rng.random()>np.exp(-diff/(3*heat))):continue
  new=live.copy();row,col=np.nonzero(bundle[j]>=0);new[bundle[j[row],col]]=T[row,j[row]]
  if (new<0).any():continue
  live=new;cost+=diff
  if cost<best-1e-6:cost=accept(live,it)
  if it%70==0:print('it',it,best,cost,flush=True)
  if best<37388:break
optimize(39)
