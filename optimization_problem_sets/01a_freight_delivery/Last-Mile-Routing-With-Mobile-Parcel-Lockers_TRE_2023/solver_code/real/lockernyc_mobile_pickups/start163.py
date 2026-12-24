import time,sys,os,json,math,hashlib,warnings
from pathlib import Path as P
for k in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS']:os.environ[k]='1'
import numpy as np
from numba import njit
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy import sparse
warnings.filterwarnings("ignore",message="Unrecognized options detected.*")
here=P(__file__).resolve().parent
instance=P(os.getenv('OR494FILE',str(here.parents[1]/'inputs31/P0494-real/instance.json'))).resolve()
sha=hashlib.sha256(instance.read_bytes()).hexdigest()
assert sha=='e6ee715b97c6576e5dd7617c2ee7b64ab95563adbeab02798a49efc2219bf9ad'
d=json.loads(instance.read_bytes());tasks=d['site_hour_tasks'];n=len(tasks)
assert [v['id']for v in tasks]==list(range(1,n+1))and d['round_capacity']==20 and d['fixed_cost']==120 and d['fleet_limit']==8 and all(t['service']==60 for t in tasks)
sites=[d['depot']]+[v['site'] for v in tasks]
D=np.array(d['road_quarter_km'],np.int64)[np.ix_(sites,sites)].copy()
q,e,l=[np.array([0]+[t[k]for t in tasks],np.int64) for k in ['parcels','early','late']]
assert min(q[1:])>0 and max(q)<=20 and D.min()>=0 and l.max()==1440
S=10000
def tour(z):
 from heapq import heappush,heappop
 now=0;delay=0;drive=0;loss=0;count=0;prev=0;line=[];heap=[]
 for i in list(z)+[0]:
  i=int(i);leg=int(D[prev,i]);now+=leg;drive+=leg;prev=i
  if i==0:
   assert count>0
   count=0
   line.append([0,now,0]);continue
  count+=int(q[i]);assert count<=20
  heappush(heap,now-int(e[i]));heappush(heap,now-int(l[i]));heappop(heap)
  line.append([i,now,max(0,-heap[0])]);now+=60
 previous=10**8
 for row in line[::-1]:
  if row[0]:
   previous=min(previous,row[2]);row[2]=previous
 route=[[0,0]]
 for i,t,delta in line:
  if i:delay=delta
  route.append([i,t+delay])
  if i:loss+=max(int(e[i])-t-delay,0,t+delay-int(l[i]))
 return (120+loss+drive),route
def sol(routes):
 data=[tour(z)for z in routes];seq=sorted([int(k)for z in routes for k in z if k])
 assert len(data)<=8 and seq==list(range(1,n+1))
 return dict(problem_id='P0494',instance_id='lockernyc_mobile_pickups',instance_sha256=sha,decisions=dict(routes=[y[1]for y in data],objective=sum(k[0]for k in data)))
def replay(routes,prefix):
 import subprocess
 z=sol(routes);v=z['decisions']['objective']
 f=P(prefix+'.json').resolve();f.write_text(json.dumps(z))
 path=here.parents[3]/'base/P0494/solver_code/check_feasibility.py'
 chk=P(os.getenv('OR494CHECK',str(path)))
 cp=subprocess.run([sys.executable,'-B',str(chk),'--scale','real','--case',z['instance_id'],'--instance-file',str(instance),'--solution',str(f),'--strict'],capture_output=True,timeout=40)
 if cp.returncode:print(cp.stdout[-320:],cp.stderr[-420:])
 out=json.loads(cp.stdout);assert out['strict']and out['passed'] and out['instance_sha256']==sha and out['value']==v
 f.with_suffix('.strict').write_bytes(cp.stdout)
 print('verified',f.name,v,len(routes),flush=True)
 return v
def read(p):
 z=json.loads(P(p).read_bytes())
 return [tuple(t[0]for t in s[1:-1])for s in z['decisions']['routes']]
if __name__=='__main__':
 seed=read(here/'seed.json');print([(tour(z)[0],z)for z in seed]);replay(seed,'test163')
