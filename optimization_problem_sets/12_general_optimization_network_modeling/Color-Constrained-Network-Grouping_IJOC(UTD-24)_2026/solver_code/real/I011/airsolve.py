"""Exact search using true twins on the graph after removing same-color edges."""
from native import read,save,sha,BASE
from native import DATA as home,unpack,P
import numpy as np, sys,itertools,collections
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components,maximum_flow,breadth_first_order
def init():
 global data,nodes,blocks,links,extra,c,g,C,N,w,lo,hi,nb,tail,stubs
 data=read(home/'instance.json')
 assert data['dataset']=='BTS-ONTIME-2023-2024' and all(data['counts'][k]>=v for k,v in data['minimum'].items())
 arrays={}
 for k,v in data['arrays'].items():
  q=unpack(home/v['file'],P(v['file']));assert sha(q)==v['sha256'];arrays[k]=np.load(q,mmap_mode='r')
 nodes,blocks,links,extra=[arrays[k]for k in ('nodes','blocks','links','extra')]
 c=nodes[:,1];C=len(blocks);N=len(c);w=blocks[:,1].copy();hi=w.cumsum();lo=hi-w
 g=np.repeat(np.arange(C,dtype='i4'),w)
 nb=[set()for _ in range(C)]
 for i,j in extra.tolist():nb[i].add(j);nb[j].add(i)
 tail=[set(c[a:b].tolist())for a,b in zip(lo,hi)]
 assert np.all(c[links[:,0]]==c[links[:,1]]) and np.all(g[links[:,0]]!=g[links[:,1]])
 stubs=np.bincount(g[links.ravel()],minlength=C)
 assert int(w@(w-1)//2+sum(w[i]*sum(w[j]for j in nb[i])for i in range(C))//2+len(links))==data['counts']['edges']
def groups(allowed):
 remain=set(allowed)
 while remain:
  cc={remain.pop()};q=list(cc)
  for i in q:
   z=nb[i]&remain;remain-=z;cc.update(z);q.extend(z)
  yield cc
def compact():
 # No rotation edge can be interior. A split cell has an excluded twin incident
 # to the selected vertex and ALL its internal neighbors: cut >= degree+1.
 active={i for i in range(C)if len(tail[i])==w[i]}
 sizes=[len(active)]
 while True:
  drop=set()
  for cc in groups(active):
   if len(cc)==1:
    i=next(iter(cc))
    if w[i]<3 or any(not tail[j]<=tail[i]for j in nb[i]):drop.add(i)
   else:
    colors=set().union(*(tail[i]for i in cc))
    for i in cc:
     if any(not tail[j]<=colors for j in nb[i]):drop.add(i)
  if not drop:break
  active-=drop;sizes.append(len(active))
 return list(groups(active)),sizes
def connected_sets(cc):
 # Enumerate all connected nonempty subsets once with a fixed lowest vertex.
 def add(s,used,can,blocked):
  yield s
  while can:
   i=can.pop();blocked.add(i)
   if not tail[i]&used:
    yield from add(s|{i},used|tail[i],can|((nb[i]&cc)-blocked),blocked.copy())
 blocked=set()
 for i in sorted(cc):
  blocked.add(i)
  yield from add({i},tail[i],(nb[i]&cc)-blocked,blocked.copy())
def strength(s):
 # In a class of true twins the cut as a function of the number on one
 # side is concave. Its minimum is at an endpoint or isolates one vertex.
 s=list(s);m=len(s)
 if m==1:return int(w[s[0]]-1)
 cap=np.zeros((m,m),dtype='i4')
 for i,a in enumerate(s):
  for j,b in enumerate(s):
   if b in nb[a]:cap[i,j]=w[a]*w[b]
 d=min(w[a]-1+sum(w[b]for b in s if b in nb[a])for a in s)
 net=csr_matrix(cap)
 return int(min(d,min(maximum_flow(net,0,j).flow_value for j in range(1,m))))
def exact():
 part,sizes=compact();dist=collections.Counter(map(len,part))
 print('pruning',sizes,'component size histogram',dist,flush=True)
 count=0;cands=[]
 for cc in part:
  for s in connected_sets(cc):
   count+=1
   color=set().union(*(tail[i]for i in s))
   assert len(color)==sum(w[i]for i in s)
   if any(not tail[j]<=color for i in s for j in nb[i]-s):continue
   cut=int(sum(stubs[i]+w[i]*sum(w[j]for j in nb[i]-s) for i in s))
   if 0<cut<len(color)-1 and cut<strength(s):cands.append((cut,sorted(s)))
 print('initial',count,len(cands),flush=True)
 # Translate the nonempty complement test into a quotient graph; components
 # inside a cell are complete. All rotation edges are represented.
 R=np.vstack((extra,g[links]))
 whole=csr_matrix((np.ones(len(R),dtype='i4'),(R[:,0],R[:,1])),shape=(C,C))
 assert connected_components(whole,directed=False,return_labels=False)==1
 reject=[]
 for cut,s in sorted(cands,key=lambda v:(-v[0],v[1])):
  mask=np.ones(C,bool);mask[s]=False
  net=whole[mask,:][:,mask]
  if connected_components(net,directed=False,return_labels=False)==1:break
  reject.append([cut,s])
 else:raise RuntimeError('no feasible candidate')
 x=dict(pruning=sizes,components={str(k):v for k,v in dist.items()},considered=count,before_complement=len(cands),rejected=reject,objective=cut,winning_cells=s,connectivity=strength(s),input_sha256=sha(home/'instance.json'))
 print('winner',cut,s,x['connectivity'],len(reject),flush=True)
 save(P('proof.json'),x)
 forest(s,cut)
def forest(s,cut):
 # Build both real spanning trees, no fixed-forest constraint.
 mask=np.zeros(C,bool);mask[s]=True
 A=np.flatnonzero(mask[g]).astype('i4')
 isA=mask[g]
 beta=np.zeros(N,bool)
 for i in s:
  for j in nb[i]-set(s):beta[lo[j]:hi[j]]=True
 for u,v in (links.T,links.T[::-1]):beta[v[isA[u]&~isA[v]]]=True
 B=np.flatnonzero(beta)
 ends=np.vstack((lo[extra],links)).astype('i4')
 r=g[ends]
 keep=mask[r[:,0]]==mask[r[:,1]]
 left,right=r[keep].T;eid=np.flatnonzero(keep)
 mat=csr_matrix((np.ones(len(eid),'i4'),(left,right)),shape=(C,C))
 assert connected_components(mat,directed=False,return_labels=False)==2
 key=np.minimum(left,right).astype('i8')*C+np.maximum(left,right)
 order=np.argsort(key);q=key[order]
 trees=[]
 for root in (s[0],int(np.argmax(~mask))):
  order2,par=breadth_first_order(mat,root,directed=False)
  v=order2[1:];u=par[v];need=np.minimum(u,v).astype('i8')*C+np.maximum(u,v)
  ix=np.searchsorted(q,need);assert np.array_equal(q[ix],need)
  trees.append(ends[eid[order[ix]]])
 others=np.ones(N,bool);others[lo]=False
 nodes2=np.flatnonzero(others).astype('i4');star=np.column_stack((nodes2,lo[g[nodes2]])).astype('i4')
 gamma=np.vstack([star,*trees]);assert gamma.shape==(N-2,2)
 np.save(P('gamma.npy'),gamma)
 save(P('candidate.json'),dict(alpha=A.tolist(),beta=B.tolist(),gamma='gamma.npy',gamma_sha256=sha(P('gamma.npy')),objective=cut,input_sha256=sha(home/'instance.json')))
if __name__=='__main__':init();exact()
