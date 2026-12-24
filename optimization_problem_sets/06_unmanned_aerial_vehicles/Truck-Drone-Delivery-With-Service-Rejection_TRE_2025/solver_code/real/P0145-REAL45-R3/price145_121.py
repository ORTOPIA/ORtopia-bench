"""Single-vehicle empirical P0145. A separate time-expanded price
calculation supplies a lower bound. Replay always uses exact input clocks."""
import os,sys,time,json,hashlib,tempfile,warnings
from pathlib import Path
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','NUMBA_NUM_THREADS'):
 os.environ[var]='1'
import numpy as np
from numba import njit
from scipy.optimize import linprog
warnings.filterwarnings('ignore',message='Unrecognized options detected:.*threads.*')
V=54;END=53;H=14400;N=52;Q=26946;NEG=-10**13
PIN='3c6ba4787eff1a5ec5ba38291a0f3e0bf2a4d84cc7177ebda5f751871683e013'

def variant():
 name,ip,op,secs=sys.argv[1:]
 stop=min(time.monotonic()+min(float(secs),4200),float(os.getenv('OR_UNTIL','inf')))-6
 inp=Path(ip).resolve();dst=Path(op).resolve();base=Path(__file__).resolve().parent
 root=Path(os.environ.get('OR_ROOT',base.parent))
 assert name=='P0145-real' and hashlib.sha256(inp.read_bytes()).hexdigest()==PIN
 if (root/'real/r3/api.py').is_file():sys.path.insert(0,str(root/'real/r3'))
 else:sys.path.insert(0,str(base.parent/'src/real/r3'))
 tmp=Path(tempfile.mkdtemp(prefix='real-P0145-',dir=dst.parent))
 os.environ.update(PID='P0145',ATTEMPT=os.environ.get('OR_ATTEMPT','120'),DEADLINE=str(time.time()+stop-time.monotonic()),REAL_CASE=str(inp.parent),REAL_OUT=str(tmp),REAL_FILE=str(dst),REAL_SHA=PIN)
 import api
 scope=dict(x=api.x)
 source=Path(api.__file__).with_name('tr_P0145.py').read_text(encoding='utf-8-sig')
 assert '# Greedy segment extension' in source
 exec(compile(source.split('# Greedy segment extension')[0],str(Path(api.__file__).with_name('tr_P0145.py')),'exec'),scope)
 check=scope['check']
 files=[base/'inputs31'/name/'best.json',inp.parent/'best.json']+list((root/'runs').glob(name+'_*/result.json'))
 best=10**10
 for f in files:
  if not f.exists():continue
  try:
   doc=json.loads(f.read_bytes());assert doc['instance_sha256']==PIN
   dec=doc['decisions'];cost,plan=check(dec['route'],[(r['launch'],r['customer'],r['recover'])for r in dec['flights']])
   if cost<best:best=cost;warm=plan
  except (ValueError,KeyError,AssertionError,IndexError):continue
 if best==10**10:
  warm=api.warm();best,warm=check(warm['route'],[(r['launch'],r['customer'],r['recover'])for r in warm['flights']])
 d=api.x
 assert d['customers']==list(range(1,53)) and d['vehicles']==[0] and d['origin']==0 and d['destination']==53
 assert (d['truck_capacity'],d['endurance'],d['truck_cost'],d['drone_cost'],d['horizon'])==(Q,840,200,50,H)
 assert set(d['alpha'].values())=={100}
 W=np.array(d['truck_time'],np.int64);F=np.array(d['drone_time'],np.int64)
 def col(key):return np.array([0]+[d[key][str(j)]for j in d['customers']]+[0],np.int64)
 wt=col('demand');due=col('deadline');reward=col('beta')
 allowed=np.zeros(V,np.bool_);allowed[d['drone_eligible']]=True
 attempt=int(float(os.environ['ATTEMPT']))
 return api,check,best,warm,(W,F,wt,due,reward,allowed),attempt,stop,tmp
@njit
def put(t,c,pred,n,site,stamp,value,source):
 # At a fixed truck position the cheaper and earlier label dominates.
 h=n[site];i=0
 while i<h and t[site,i]<stamp:
  if c[site,i]<=value:return
  i+=1
 if i<h and t[site,i]==stamp and c[site,i]<=value:return
 j=i
 while j<h and c[site,j]>=value:j+=1
 if i==h and h==t.shape[1]:return
 # Cap the label count for primal speed. No inference from these labels
 # is used to compute a lower bound.
 nn=min(t.shape[1],h-j+i+1)
 if j==i:
  for q in range(nn-1,i,-1):
   t[site,q]=t[site,q-1];c[site,q]=c[site,q-1];pred[site,q]=pred[site,q-1]
 elif j>i+1:
  for q in range(j,h):
   t[site,i+1+q-j]=t[site,q];c[site,i+1+q-j]=c[site,q];pred[site,i+1+q-j]=pred[site,q]
 n[site]=nn;t[site,i]=stamp;c[site,i]=value;pred[site,i]=source

@njit
def split(seq,l,W,F,wt,due,reward,allowed,t,c,prev,n):
 running=np.empty(92,np.int64);costs=running.copy()
 n[:]=0;n[0]=1;t[0,0]=0;c[0,0]=0
 rejection=reward.sum();load=0;length=l+1
 for i in range(length):
  u=seq[i];v=seq[i+1];load+=wt[v];rejection-=reward[v]
  for a in range(n[i]):
   now=t[i,a];fee=c[i,a]
   tm=now+W[u,v]
   if tm>H:continue
   val=fee+200*W[u,v]
   if v!=END:val+=100*max(0,tm-due[v])
   put(t,c,prev,n,i+1,tm,val,i*256+a)
  if not allowed[v] or F[u,v]>840:continue
  # The first order after the launch site travels by drone. The truck
  # may visit any number of intervening recipients before rendezvous.
  orig=u
  for b in range(i+2,length+1):
   land=seq[b];fly=F[u,v]+F[v,land]
   for a in range(n[i]):
    start=t[i,a]
    if b==i+2:
     running[a]=start;costs[a]=c[i,a]+100*max(0,start+F[u,v]-due[v])
    tm=running[a]+W[orig,land];running[a]=tm
    val=costs[a]+200*W[orig,land];costs[a]=val+100*max(0,tm-due[land])
    if fly>840:continue
    finish=max(tm,start+fly)
    if finish>H:continue
    val+=50*fly
    if land!=END:val+=100*max(0,finish-due[land])
    put(t,c,prev,n,b,finish,val,i*256+a)
   orig=land
 if not n[length]:return 10**12,load
 return rejection+c[length,n[length]-1],load

@njit
def run_order(order,l,W,F,wt,due,reward,allowed,neighbors,iters,temp,seed):
 np.random.seed(seed)
 t=np.empty((V,92),np.int64);c=t.copy();p=t.copy();n=np.empty(V,np.int32)
 score,weight=split(order,l,W,F,wt,due,reward,allowed,t,c,p,n)
 val=score;best=order.copy();bl=l
 candidate=order.copy()
 pos=np.zeros(V,np.int32)
 for it in range(iters):
  ratio=1.-it/iters;T=500.+temp*ratio**2;press=255.+2000.*(1.-ratio)**3
  m=l;candidate[:m+2]=order[:m+2]
  pos[:]=0
  for i in range(1,l+1):pos[order[i]]=i
  op=np.random.randint(24)
  i=np.random.randint(1,m+1)
  j=np.random.randint(1,m+1)
  if np.random.random()<.57:
   v=neighbors[order[i],np.random.randint(11)]
   if pos[v]>0:j=pos[v]
  if op<5:
   if i==j:continue
   for r in range(min(i,j),max(i,j)):
    if i<j:candidate[r]=order[r+1]
    else:candidate[r+1]=order[r]
   candidate[j]=order[i]
  elif op<8:
   if i==j:continue
   candidate[i],candidate[j]=candidate[j],candidate[i]
  elif op<12:
   if i>j:i,j=j,i
   if i==j:continue
   for r in range((j-i+1)//2):
    candidate[i+r],candidate[j-r]=candidate[j-r],candidate[i+r]
  elif op<14:
   if m<5:continue
   a=np.random.randint(1,m-2);b=np.random.randint(a+1,m)
   last=np.random.randint(b+1,m+1)
   candidate[a:a+last-b]=order[b:last];candidate[a+last-b:last]=order[a:b]
  elif op==14:
   if m<3:continue
   for u in range(i,m+1):candidate[u]=order[u+1]
   m-=1
  else:
   if m==N:continue
   v=np.random.randint(1,END)
   while pos[v]>0:v=np.random.randint(1,END)
   if op>18:
    for q in range(10):
     u=neighbors[v,np.random.randint(8)]
     if pos[u]:
      j=pos[u]+np.random.randint(2);break
   if op<18:
    candidate[i]=v
   elif op<21:
    for q in range(m+1,j-1,-1):candidate[q+1]=order[q]
    candidate[j]=v;m+=1
   else:
    for q in range(i,m+1):candidate[q]=order[q+1]
    j=min(m,j)
    for q in range(m,j-1,-1):candidate[q+1]=candidate[q]
    candidate[j]=v
  new,w=split(candidate,m,W,F,wt,due,reward,allowed,t,c,p,n)
  if w<=Q and new<score:
   score=new;bl=m;best[:m+2]=candidate[:m+2]
  delta=(new-val)+press*(max(0,w-Q)-max(0,weight-Q))
  if delta<=0 or (delta<12*T and np.random.random()<np.exp(-delta/T)):
   order[:m+2]=candidate[:m+2];l=m;val=new;weight=w
 score,weight=split(best,bl,W,F,wt,due,reward,allowed,t,c,p,n)
 return best,bl,score,p,n

def pack(order,length,p,n):
 drone=[];idx=length+1;a=int(n[idx]-1)
 while idx:
  src=int(p[idx,a]);before=src//256;a=src%256
  if idx>before+1:drone.append((int(order[before]),int(order[before+1]),int(order[idx])))
  idx=before
 gone={x[1]for x in drone}
 return [int(v)for v in order[:length+2]if v not in gone],drone

def seed_order(plan):
 route=plan['route'].copy()
 for f in plan['flights']:route.insert(route.index(f['launch'])+1,f['customer'])
 ans=np.zeros(V,np.int32);ans[:len(route)]=route
 return ans,len(route)-2

def main():
 api,check,best,plan,params,attempt,stop,tmp=variant()
 W,F,wt,due,reward,allowed=params
 neighbors=np.argsort(W[:,1:53],axis=1)[:,1:]+1
 order,l=seed_order(plan);start=time.monotonic()
 # Full 0-1 knapsack lower bound on forced rejected revenue.
 profit=np.zeros(Q+1,np.int64)
 for i in range(1,END):profit[wt[i]:]=np.maximum(profit[wt[i]:],profit[:-wt[i]]+reward[i])
 bound=int(reward.sum()-profit[-1])
 store=lambda:api.save('min',best,plan,bound,method='Truck permutation search and synchronized mixed-mode split labels',checks=dict(sync=True))
 store();z=0
 while time.monotonic()<stop-4:
  t=[30000.,65000.,90000.,45000.,105000.][(z+attempt)%5]
  x,m,value,p,n=run_order(order.copy(),l,*params,neighbors,50000,t,121000+attempt*419+z)
  path,fl=pack(x,m,p,n)
  v,trial=check(path,fl);assert v==value,(value,v)
  if v<best:
   best=v;plan=trial;order=x;l=m;store()
  if z%5==0:print('exchange',z,best,round(time.monotonic()-start,2),flush=True)
  z+=1
if __name__=='__main__':main()
