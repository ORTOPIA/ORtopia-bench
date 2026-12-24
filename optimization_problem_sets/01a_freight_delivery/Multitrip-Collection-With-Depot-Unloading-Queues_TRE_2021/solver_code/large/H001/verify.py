"""Reproduce any run161/primal round without touching the previous artifacts."""
import os,sys,json,hashlib,subprocess,time
from pathlib import Path
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS','VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):os.environ[k]='1'
import numpy as np
HERE=Path(__file__).resolve().parent
if HERE.parent.name=='primal':HERE=HERE.parent
OLD=HERE.parents[1]
TASK=json.loads((OLD.parent/'tasks.json').read_bytes())['P0094-large']
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load():
    loc=Path(TASK['source'])
    assert [digest(loc/p) for p in ['instance.json','data.npz']]==TASK['hashes']
    return json.loads((loc/'instance.json').read_bytes()),dict(np.load(loc/'data.npz'))
def replay(p):
    info,a=load();d=a['distance'];n=len(a['demand'])
    packet=json.loads(Path(p).read_bytes())
    assert [packet['instance_sha256'],packet['array_sha256']]==TASK['hashes']
    sol=packet['decisions'];events=[];slots=set();vis=set();cost=0.;hist={}
    for t,i in enumerate(sol['first']):
        if i<0:continue
        start=int(sol['departure'][t]);x=start;load0=0;prev=n
        assert start>=0 and 0<=t<506
        while i>=0:
            assert 0<=i<n and i not in vis
            vis.add(i)
            load0+=int(a['demand'][i]);x=max(x+int(a['drive'][prev,i]),int(a['early'][i]))
            assert x<=a['late'][i]
            x+=int(a['service'][i]);cost+=d[prev,i]
            prev=i;i=sol['next_customer'][i]
        cost+=d[prev,n];x+=int(a['drive'][prev,n]);z=sol['duration'][t]
        assert prev==sol['last'][t] and load0<=min(13,6*z) and x<=t*6 and t+z<=506
        hist[str(load0)]=hist.get(str(load0),0)+1
        events.extend([(start,1),((t+z)*6,-1)])
        for k in range(t,t+z):assert k not in slots;slots.add(k)
    cnt=peak=0
    for _,e in sorted(events):cnt+=e;peak=max(peak,cnt)
    assert peak<=5 and len(vis)==n and cnt==0
    return dict(objective=float(cost),peak=int(peak),load_counts=hist,customers=n,trips=len(events)//2,slots=len(slots))
