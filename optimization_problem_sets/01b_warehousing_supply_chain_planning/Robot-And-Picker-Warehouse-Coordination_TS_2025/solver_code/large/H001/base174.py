"""P0174 large registered data and public model offsets."""
from pathlib import Path as F
import sys,os,json,hashlib,time,base64,subprocess
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from numba import njit
here=F(__file__).resolve().parent
root=here.parent.parent
src=root/'inputs31/P0174-large';check=(root/'../../base/P0174/solver_code/check_feasibility.py').resolve()
assert hashlib.sha256((src/'instance.json').read_bytes()).hexdigest()=='37f50a8039668f196d659f7bec166d7475b3800077eaa40e1220d2ceeba3a6ab'
assert hashlib.sha256((src/'data.npz').read_bytes()).hexdigest()=='b310d5409b5a9be3ddb5a2b1cd87b037058672b0f8033a69f9b7d2d6372b1803'
d=json.loads((src/'instance.json').read_bytes())
a=dict(np.load(src/'data.npz'))
S,R,P,I,U,H=[d[k]for k in ('racks','robots','pickers','orders','skus','handling')]
dr,dp=a['travel'].astype('i8');fr,fp=np.split(a['first'].astype('i8'),[R])
stock=a['stock'].astype('i8');dem=a['demand'].astype('i8');rack,sku=np.nonzero(stock);K=len(rack)
pos=np.full((S,U),-1,np.int32);pos[rack,sku]=np.arange(K)
def arcs(n):
    s,t=np.nonzero(np.ones((n+1,n+1),np.int8));t+=1
    pair=np.full((n+2,n+2),-1,np.int32);b=s!=t
    pair[s[b],t[b]]=np.arange(b.sum())
    return pair
def empty():
    size=0;ids={}
    def add(key,shape):
        nonlocal size
        count=int(np.prod(shape));ids[key]=np.arange(size,size+count).reshape(shape);size+=count
    for k,shape in [('orders',(R,I)),('robots_at',(R,S)),('pickers_at',(P,S)),('quantity',(R,K)),('uses',(R,K)),('robot_arrival',(R,S+2)),('picker_arrival',(P,S+2)),('start',(R,S)),('duration',(R,S)),('last_service',(S,)),('makespan',(1,))]:add(k,shape)
    for k,n,m in [('robot',R,S),('picker',P,S),('sequence',S,R)]:
        add(k+'_arc',(n,m*m+m+1));add(k+'_rank',(n,m+2));add(k+'_count',(n,))
    return np.zeros(size),ids
def load(f):
    if F(f).suffix=='.json':
        import io
        f=io.BytesIO(base64.b64decode(json.loads(F(f).read_bytes())['npz_base64']))
    z=np.load(f);v,ids=empty();v[z['index']]=z['value']
    return {key:v[ix].astype(np.int64)for key,ix in ids.items()}
def info(f):
    b=load(f)
    q=b['quantity'];ops=b['uses']
    print('makespan',b['makespan'],'rows',len(np.flatnonzero(b['pickers_at'])),'handling',b['duration'].sum(),'visits',b['robots_at'].sum())
    print('orders',b['orders'].sum(axis=1),'services',b['duration'].sum(axis=1),'robot completion',b['robot_arrival'][:,-1])
    print('quantity ratio',np.bincount(ops.sum(axis=0)), 'racks active',np.bincount(b['robots_at'].sum(0)))
    for nm,fp_,travel in [('robot',fr,dr),('picker',fp,dp)]:
        key=nm+'s_at'
        for j,v in enumerate(b[key]):
            ii=np.flatnonzero(v);path=ii[np.argsort(b[nm+'_rank'][j,ii+1])]
            if not len(path):continue
            work=b['duration'][:,path].sum() if nm=='picker' else b['duration'][j,path].sum()
            trip=fp_[j,path[0]]+travel[path[:-1],path[1:]].sum()+dr[path[-1],-1]
            done=b['last_service'][path[-1]]+dr[path[-1],-1] if nm=='picker' else b['robot_arrival'][j,-1]
            print(nm,j,len(ii),'work',work,'travel',trip,'wait',done-work-trip,'done',done,'head',path[:5])
if __name__=='__main__':info(src/'prior_solution.npz')
