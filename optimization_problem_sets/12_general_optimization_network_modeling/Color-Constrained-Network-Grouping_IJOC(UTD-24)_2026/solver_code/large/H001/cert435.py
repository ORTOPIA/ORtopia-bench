from frozen import *
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from itertools import combinations
start=time.monotonic();pid='P0435'
d,a,m=data(pid);G=m.adjacency(d,a);n=d['vertices']
degree=np.diff(G.indptr);u,v=a['edge'].T;colors=a['color']
assert (G.data==1).all() and (G-G.T).nnz==0 and not np.any(G.diagonal())
# Every member has internal degree >= cut+1. Assume cut >=100.
cap=int(degree.max()-1);k=100
U=degree>k
trace=[int(U.sum())]
while U.any():
    ext=G@(~U).astype(np.int32)
    lb=ext.copy()
    for i in range(3):
        cheap=G@(U&(ext<=i)).astype(np.int32)
        lb+=np.maximum(0,k+1-cheap)
    U[(lb>cap)|(degree-ext<=k)]=False
    trace.append(int(U.sum()))
    assert trace[-1]<trace[-2]
# Thus cut <=99. Merge vertices that must be on the same side by edge-disjoint paths.
bound=k-1
C=G@G;C.data=(C.data>bound).astype(np.int8);C.eliminate_zeros()
ncls,y=connected_components(C);classes=[int(ncls)]
while True:
    S=csr_matrix((np.ones(n,dtype='i4'),(np.arange(n),y)))
    K=S.T@G@S
    K.data=(K.data>bound).astype(np.int8);K.eliminate_zeros()
    nr,z=connected_components(K)
    if nr==ncls:break
    y=z[y];ncls=nr;classes.append(int(ncls))
sz=np.bincount(y);free=sz[y]<100;large=np.flatnonzero(sz>=100)
lo=53
free_deg=G@free.astype(np.int32)
assert free_deg[free].max()<lo+1 and 2*sz[large].min()>len(np.unique(colors))
# A cut of value >=53 must use exactly one large class. Relax all small classes to independent vertices.
survivors=[];entries=[]
for c in large:
    core=y==c;local=G@core.astype(np.int32)
    cand=free & (local+free_deg>=lo+1)
    outside=degree-local-G@cand.astype(np.int32)
    hard=int(outside[core].sum())
    cand_ids=np.flatnonzero(cand);count=len(cand_ids)
    order=cand_ids[local[cand_ids].argsort()]
    tested=0
    for j in range(count+1):
        if hard+local[order[:j]].sum()>bound:break
        for sub in combinations(cand_ids,j):
            idx=list(sub)
            if hard+local[idx].sum()>bound:continue
            tested+=1
            inside=core|cand;inside[idx]=False
            if len(np.unique(colors[inside]))!=int(inside.sum()):continue
            # Evaluate the core contributions and the residual subgraph separately.
            cut=hard+int(local[idx].sum())+int(outside[inside&cand].sum())+int(G[idx][:,cand&inside].sum())
            if not (lo<=cut<=bound): continue
            adj=G@inside.astype(np.int32)
            assert cut==int(adj[~inside].sum())
            if adj[inside].min()<=cut:continue
            if not np.all(np.isin(colors[(adj>0)&~inside],colors[inside])):continue
            survivors.append((cut,inside))
    entries.append([int(c),int(sz[c]),count,hard,tested])
assert survivors
best=max(cut for cut,_ in survivors)
for cut,inside in sorted(survivors,key=lambda x:-x[0]):
    if cut==best and m.check_membership(d,a,G,inside)==best:
        sol=dict(members=np.flatnonzero(inside).astype('i4'),forest=m.forest(d,a,inside))
        break
else:raise AssertionError
write(pid,dict(method='Exact minimum-degree pruning and exhaustive cut enumeration',max_degree=int(degree.max()),prune_trace=trace,classes=classes,fringe=int(free.sum()),fringe_max_degree=int(free_deg[free].max()),palette=int(len(np.unique(colors))),enumeration=entries,surviving_cuts=[int(cut) for cut,_ in survivors],lower=int(best),upper=int(best),seconds=time.monotonic()-start),sol)
