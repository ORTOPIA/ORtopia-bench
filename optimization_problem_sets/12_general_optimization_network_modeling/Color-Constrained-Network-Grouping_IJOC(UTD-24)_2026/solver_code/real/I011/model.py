"""Independent primal checker. Accept arbitrary selected sets and arbitrary spanning trees."""
import airsolve as db
from native import read,save,sha,ROOT,BASE
import numpy as np,sys,itertools
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components,maximum_flow
from pathlib import Path
p=db.home
def idx(a):
 assert isinstance(a,list)and len(a)and all(type(i)==int and 0<=i<db.N for i in a)and len(set(a))==len(a)
 return np.array(sorted(a),dtype='i4')
def check(x,path,regress=False):
 n=db.N
 assert set(x)=={'input_sha256','alpha','beta','gamma','gamma_sha256','objective'} and x['input_sha256']==sha(p/'instance.json')
 A=idx(x['alpha']);B=idx(x['beta'])
 mask=np.zeros(n,bool);mask[A]=True
 assert not mask[B].any() and len(np.unique(db.c[A]))==len(A) and np.isin(db.c[B],db.c[A]).all()
 sched=db.blocks[:,0]//100;actual=sched+(db.blocks[:,0]%100-20)*100000
 def nearby(i,j):return (sched[i]==sched[j])|(actual[i]==actual[j])
 selection=np.unique(db.g[A])
 relevant=np.flatnonzero(np.isin(sched,sched[selection])|np.isin(actual,actual[selection]))
 v=np.concatenate([np.arange(db.lo[b],db.hi[b])for b in relevant]);outside=v[~mask[v]]
 u,t=db.links.T;hit=mask[u]^mask[t]
 neighbors=np.r_[outside,u[hit&mask[t]],t[hit&mask[u]]]
 assert np.array_equal(B,np.unique(neighbors))
 # Count every cross pair only once. The extra links are between different airports.
 cut=int(hit.sum())+sum(int((db.g[A]==i).sum())*int(nearby(i,db.g[outside]).sum())for i in selection)
 assert type(x['objective'])==int and x['objective']==cut and 0<cut<len(A)-1
 S=db.g[A];adj=nearby(S[:,None],S[None,:]);np.fill_diagonal(adj,False)
 assert adj.sum(axis=1).min()>cut
 # Independent unweighted graph min cut, no twin lemma in the verifier.
 if adj.sum()==len(A)*(len(A)-1):strength=len(A)-1
 else:
  H=csr_matrix(adj.astype('i4'));strength=min(int(maximum_flow(H,0,j).flow_value)for j in range(1,len(A)))
 assert strength>cut
 assert x['gamma']=='gamma.npy';q=unpack(path/x['gamma'],Path('gamma.npy'));assert sha(q)==x['gamma_sha256']
 edges=np.load(q,mmap_mode='r',allow_pickle=False)
 assert edges.shape==(n-2,2) and edges.dtype.kind in 'iu'
 key=np.sort(np.minimum(u,t).astype('i8')*n+np.maximum(u,t))
 def valid(e):
  i,j=e.T
  assert np.all((i>=0)&(j>=0)&(i<n)&(j<n)&(i!=j))and np.all(mask[i]==mask[j])
  far=~nearby(db.g[i],db.g[j])
  if far.any():
   want=np.minimum(i[far],j[far]).astype('i8')*n+np.maximum(i[far],j[far])
   z=np.searchsorted(key,want);assert np.all(z<len(key))and np.array_equal(key[z],want)
 for offset in range(0,len(edges),500000):valid(edges[offset:offset+500000])
 if regress:
  for e in [[[A[0],B[0]]],[[A[0],A[0]]]]:
   try:valid(np.array(e))
   except AssertionError:continue
   raise RuntimeError('bad tree edge')
 H=csr_matrix((np.ones(n-2,'i1'),(edges[:,0],edges[:,1])),shape=(n,n))
 assert connected_components(H,directed=False,return_labels=False)==2
 return dict(alpha=len(A),beta=len(B),gamma=len(edges),components=2,cut=cut,edge_connectivity=strength)

from native import *
def replay(x,path):
 db.init()
 return check(x,path)
if __name__=='__main__':
 x=read(RESULT)['decisions']
 z=replay(x,ANSWER);print(z)
 save(P('receipt.json'),dict(input_sha256=sha(INPUT),verified=z))
