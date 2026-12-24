"""Input integrity and route reconstruction for P0494-large H001."""
from pathlib import Path
import os,hashlib,sys,json,base64,io,subprocess
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
HERE=Path(__file__).resolve().parent
OLD=HERE.parents[2]/'P0494-large'
task=json.loads((OLD.parent/'tasks.json').read_bytes())['P0494-large']
inp=Path(task['source']);f=OLD/'from_n1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert __debug__ and [sha(inp/i) for i in ('instance.json','data.npz')]==task['hashes']
with np.load(inp/'data.npz')as z:a=dict(z)
M=29;N=len(a['site'])
nodes=np.r_[a['site']+1,0]
C=1.4*(a['km']*a['rate'])[np.ix_(nodes,nodes)];T=3.*a['km'][np.ix_(nodes,nodes)]
S=a['service'][a['site']];q=a['demand'];lo=a['early'];hi=a['late']
FIX=2*a['fixed'].sum()
def decode(z):
    nxt={i:(j,u)for i,j,u in zip(z['tail'],z['head'],z['via_depot'])}
    routes=[]
    for start in z['starts']:
        i=start;p=[];v=[]
        while True:
            v.append(i)
            if i not in nxt:break
            i,d=nxt.pop(i)
            if d:p.append(v);v=[]
        p.append(v);routes.append(p)
    assert not nxt
    return routes
def encode(routes):
    assert len(routes)==M
    tt=np.zeros(N);starts=[];ends=[];e=[];seen=set();g=0.
    for route in routes:
        starts.append(route[0][0]);ends.append(route[-1][-1])
        t=0.;prev=-1
        for trip in route:
            assert 0<q[trip].sum()<=16
            u=N
            for j,v in enumerate(trip):
                assert v not in seen;seen.add(v)
                if prev>=0:e.append((prev,v,int(j==0)))
                t+=T[u,v];g+=C[u,v];tt[v]=t;t+=S[v];u=prev=v
            t+=T[u,N];g+=C[u,N]
    assert len(seen)==N
    tail,head,via=np.array(e,dtype=np.int64).T
    sol=dict(starts=np.array(starts),ends=np.array(ends),tail=tail,head=head,via_depot=via,time=tt,used=np.arange(M))
    return sol,float(FIX+g+3*np.maximum(0,np.maximum(tt-hi,lo-tt)).sum())
