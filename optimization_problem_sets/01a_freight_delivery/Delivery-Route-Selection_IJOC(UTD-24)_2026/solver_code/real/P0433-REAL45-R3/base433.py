import sys,os,gzip,json,hashlib,math,time
for k in ('NUMBA_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):os.environ[k]='1'
from pathlib import Path as P
import numpy as np
from numba import njit
root=P(__file__).resolve().parents[2]
r=root/'inputs31/P0433-real'
raw=(r/'instance.json').read_bytes();d=json.loads(raw)
assert hashlib.sha256(raw).hexdigest()=='5ecbfa35f7cf471d0ded8da48401f19c6c1cf376a854a7a83ef308823f82c1f9'
n=len(d['requests']);m=d['variables']
def build():
    raw=(r/'columns.tsv.gz').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==d['columns_sha256']=='29f5d705e65b26ec182c9b445c29ed5c17b49a539dad9f92ccdcd5da13638ba6'
    rows=gzip.decompress(raw).splitlines()
    assert rows[0]==b'cost_ds\trequests_zero_based' and len(rows)==m+1
    cost=np.zeros(m,np.int64)
    seq=np.full((m,60),-1,np.int32)
    size=np.zeros(m,np.int32)
    for j,q in enumerate(rows[1:]):
        a,b=q.split()
        p=[int(k) for k in b.split(b',')]
        assert len(set(p))==len(p) and min(p)>=0 and max(p)<n
        cost[j]=int(a);size[j]=len(p);seq[j,:len(p)]=p
    assert np.array_equal(seq[:n,0],np.arange(n)) and np.all(size[:n]==1)
    np.savez('table433.npz',seq=seq,size=size,cost=cost)
if not P('table433.npz').is_file():build()
a=np.load('table433.npz');seq=a['seq'];size=a['size'];cost=a['cost']
if __name__=='__main__':
    print('request',n,'routes',m)
    print('attributes',np.array([q[4] for q in d['requests']])[:20])
    for gap in [1,n,2*n,n-1,n+1,2*n-1,2*n+1,3*n,4*n,5*n,6*n,7*n,8*n,9*n]:
        print('lag',gap,np.sum(seq[n:-gap,1]==seq[n+gap:,0]),np.sum(seq[n:-gap,0]==seq[n+gap:,0]))
    print('first requests',seq[n:n+20,0]);print(seq[n:n+20,1])
    lines=seq[n:]
    for i in range(0,len(lines)-1500,5000):
        x=lines[i:i+5000]
        print('range',n+i,np.sum(x[:-1,1]==x[1:,0]),len(set(x[:,0])),round(size[n+i:n+i+5000].mean(),1),np.sum(size[n+i:n+i+5000]==60))
