"""P0048 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    g=a['group'];n=len(g);G=int(g.max())+1
    src,dst=s['source'],s['target'];entry,ext=s['entry'],s['exit'];xy=np.vstack((a['xy'],a['depot']))
    if (len(entry)!=G or len(src)!=G+d['vehicles'] or not np.array_equal(np.sort(g[entry]),np.arange(G))
        or np.any(g[entry]!=g[ext]) or np.any(entry==ext)):return dict(passed=False,objective=0.)
    edge={u:v for u,v in zip(src,dst) if u!=n};inner=dict(zip(entry,ext));seen=set()
    start=dst[src==n]
    if len(start)!=d['vehicles']:return dict(passed=False,objective=0.)
    cost=float(np.linalg.norm(xy[src]-xy[dst],axis=1).sum())
    for node in start:
        cargo=0
        while node!=n:
            if node not in inner or node in seen:return dict(passed=False,objective=cost)
            seen.add(node);end=inner[node];ids=np.flatnonzero(g==g[node]);cargo+=a['demand'][ids].sum()
            path=[node,*ids[(ids!=node)&(ids!=end)],end];cost+=np.linalg.norm(np.diff(xy[path],axis=0),axis=1).sum()
            if end not in edge:return dict(passed=False,objective=cost)
            node=edge[end]
        if cargo>d['capacity']:return dict(passed=False,objective=cost)
    return dict(passed=len(seen)==G,objective=float(cost),served_clusters=len(seen))
