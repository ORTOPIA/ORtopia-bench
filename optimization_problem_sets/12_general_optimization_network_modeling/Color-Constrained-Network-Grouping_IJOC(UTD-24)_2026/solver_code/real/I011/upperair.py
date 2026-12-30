"""Independent upper certificate via exhaustive cell masks after a necessary pruning."""
import airsolve as d
from native import read,save,sha
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components,maximum_flow
import numpy as np
d.init();home=d.home
x=read(d.P('receipt.json'));best=x['verified']['cut']
assert x['input_sha256']==sha(home/'instance.json')
# Confirm all complete joins and the same-color-only nature of remaining links.
k=d.blocks[:,0];a=k//100;b=a+(k%100-20)*100000
def pairs(v):
 order=np.argsort(v);v=v[order]
 for i,j in enumerate(order):
  l=i+1
  while l<len(v)and v[l]==v[i]:
   yield tuple(sorted((int(j),int(order[l]))));l+=1
expected=set(pairs(a))|set(pairs(b));assert len(expected)==len(d.extra)and expected==set(map(tuple,np.sort(d.extra,axis=1).tolist()))
assert np.array_equal(d.c[d.links[:,0]],d.c[d.links[:,1]])
assert np.all(a[d.g[d.links[:,0]]]%100000!=a[d.g[d.links[:,1]]]%100000)
# For a strict improvement each member needs strictly more than best+1
# internal neighbors. All selected cells are reachable without rotation edges.
live=np.array([len(d.tail[i])==d.w[i] for i in range(d.C)])
deg=d.w-1
u,v=d.extra.T
rounds=[]
while True:
 rounds.append(int(live.sum()))
 ok=live[u]&live[v]
 M=csr_matrix((np.ones(ok.sum(),'i4'),(u[ok],v[ok])),shape=(d.C,d.C))
 D=deg+M@d.w+M.T@d.w
 remove=live&(D<=best+1)
 if remove.any():live[remove]=False;continue
 n,labels=connected_components(M,directed=False)
 groups={}
 for i in np.flatnonzero(live):groups.setdefault(labels[i],[]).append(i)
 for G in groups.values():
  colors=set().union(*(d.tail[i] for i in G))
  for i in G:
   if any(d.tail[j]-colors for j in d.nb[i]):remove[i]=True
 if not remove.any():break
 live[remove]=False
tested=0;above=0
print('sizes',rounds,'clusters',len(groups),'maximum',max(map(len,groups.values()),default=0),flush=True)
for G in groups.values():
 for mask in range(1,1<<len(G)):
  tested+=1
  S=[i for j,i in enumerate(G)if mask>>j&1]
  colors=set().union(*(d.tail[i]for i in S))
  if len(colors)!=sum(d.w[S]) or any(d.tail[j]-colors for i in S for j in d.nb[i]):continue
  cut=sum(int(d.stubs[i])+int(d.w[i])*sum(int(d.w[j])for j in d.nb[i] if j not in S)for i in S)
  if cut<=best or cut>=len(colors)-1:continue
  above+=1
  # Direct upper tests: isolating a vertex, then separating whole cells.
  if any(d.w[i]-1+sum(d.w[j]for j in S if j in d.nb[i])<=cut for i in S):continue
  cap=csr_matrix(np.array([[int(d.w[i]*d.w[j])if i in d.nb[j]else 0 for j in S]for i in S],dtype='i4'))
  if any(maximum_flow(cap,0,t).flow_value<=cut for t in range(1,len(S))):continue
  raise RuntimeError(('unresolved upper',S,cut))
out=dict(upper=best,achieved=best,live_cells=rounds,clusters=len(groups),all_masks=tested,unresolved=0,need_flow_or_degree=above,input_sha256=x['input_sha256'],checker_sha256=sha(__file__))
save(d.P('upper.json'),out);print(out)
