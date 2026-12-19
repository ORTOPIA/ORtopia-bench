"""P0049 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import shortest_path

def distances(d,a):
    e=a['arcs'];graph=sparse.csr_matrix((np.ones(len(e)),e.T),shape=(d['hardware'],d['hardware']))
    return shortest_path(graph,directed=True,unweighted=True)

def verify(d,a,s):
    w=s['layout'];T,Q=w.shape;H=d['hardware'];site=a['site_noise'];arcnoise=a['arc_noise']
    arcs=a['arcs'];pairs=a['cross'];ratio=a['ratio'];edges=np.full((H,H),-1,dtype=int);edges[arcs[:,0],arcs[:,1]]=np.arange(len(arcs))
    if w.min()<0 or w.max()>=H:return dict(passed=False,objective=0.)
    occupancy=np.bincount(w[0],minlength=H)
    if occupancy.max()>1 or any(not np.array_equal(np.bincount(layer,minlength=H),occupancy) for layer in w):
        return dict(passed=False,objective=0.)
    dist=distances(d,a);swaps=dist[w[:-1],w[1:]].sum();noise=T*site@occupancy
    cross=np.bincount(pairs[:,0],weights=np.maximum(ratio-1,0)*site[pairs[:,1]]*occupancy[pairs[:,1]],minlength=len(arcs))
    for t,layer in enumerate(a['gates']):
        selected=edges[w[t,layer[:,0]],w[t,layer[:,1]]]
        if selected.min()<0:return dict(passed=False,objective=0.)
        noise+=(arcnoise[selected]+cross[selected]).sum()
    return dict(passed=True,objective=float((1-d['tradeoff'])*swaps+d['tradeoff']*noise),movement=float(swaps))
