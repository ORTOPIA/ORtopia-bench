"""P0435 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components, minimum_spanning_tree, maximum_flow

def adjacency(d,a):
    e=a['edge'];n=d['vertices'];return sparse.csr_matrix((np.ones(len(e)*2,dtype='int32'),(e.T.ravel(),e[:,::-1].T.ravel())),shape=(n,n))

def exceeds_cut(graph,k):
    """A packing of k+1 disjoint spanning trees certifies a lower bound.
    Failing that sufficient test, compute exact unit s-t flows from a common root."""
    size=graph.shape[0]
    if size<=1 or np.diff(graph.indptr).min()<=k:return False
    if connected_components(graph,directed=False,return_labels=False)!=1:return False
    remain=sparse.triu(graph,1).tocsr();rng=np.random.default_rng(72)
    for _ in range(k+1):
        e=remain.tocoo()
        if len(e.data)<size-1:break
        weighted=sparse.csr_matrix((rng.random(len(e.data))+.1,(e.row,e.col)),shape=graph.shape)
        tree=minimum_spanning_tree(weighted).tocoo()
        if len(tree.data)!=size-1:break
        remain=remain-sparse.csr_matrix((np.ones(size-1,dtype='int32'),(tree.row,tree.col)),shape=graph.shape)
    else:return True
    root=int(np.diff(graph.indptr).argmin())
    return all(maximum_flow(graph,root,j).flow_value>k for j in range(size) if j!=root)

def check_membership(d,a,graph,members):
    inside=np.asarray(members,bool);outside=~inside;n=len(inside)
    if n!=d['vertices'] or inside.sum()<2 or not np.any(outside):return None
    colors=a['color'];selected=colors[inside]
    if np.unique(selected).size!=selected.size:return None
    counts=graph@inside.astype('int32');boundary=outside&(counts>0)
    if not np.all(np.isin(colors[boundary],selected)) or not np.any(boundary):return None
    cut=int(counts[boundary].sum())
    if counts[inside].min()<=cut:return None
    if connected_components(graph[outside][:,outside],directed=False,return_labels=False)!=1:return None
    if not exceeds_cut(graph[inside][:,inside],cut):return None
    return cut

def verify(d,a,s):
    bad=dict(passed=False);n=d['vertices'];edge=a['edge'];e=len(edge)
    members=np.asarray(s['members']);f=np.asarray(s['forest'])
    for v,cap in ((members,n),(f,e)):
        if v.ndim!=1 or v.dtype.kind not in 'iu' or np.any((v<0)|(v>=cap)) or len(np.unique(v))!=len(v):return bad
    inside=np.zeros(n,bool);inside[members]=True
    if len(f)!=n-2 or np.any(inside[edge[f,0]]!=inside[edge[f,1]]):return bad
    tree=sparse.csr_matrix((np.ones(len(f)),(edge[f,0],edge[f,1])),shape=(n,n))
    if connected_components(tree,directed=False,return_labels=False)!=2:return bad
    value=check_membership(d,a,adjacency(d,a),inside)
    return bad if value is None else dict(passed=True,objective=float(value),selected=len(members),forest_edges=len(f),strict_induced_cut_check=True)
