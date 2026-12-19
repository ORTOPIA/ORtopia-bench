"""P0198 registered large-instance feasibility checks."""

import numpy as np

def neighbors(d,a):
    n=d['vertices'];e=a['edges'];node=e.T.ravel();other=e[:,::-1].T.ravel()
    degree=np.bincount(node,minlength=n)
    ix=np.argsort(node,kind='stable');row=node[ix]
    slot=np.arange(len(row))-np.repeat(np.cumsum(degree)-degree,degree)
    table=np.full((n+1,3),n,dtype='i4');table[row,slot]=other[ix]
    return table

def verify(d,a,s):
    n=d['vertices'];table=neighbors(d,a);v=s['members'];p=s['offset'];width=np.diff(p)
    ok=(p[0]==0 and p[-1]==len(v) and len(v)==n and v.min()>=0 and v.max()<n and
        np.all(np.bincount(v,minlength=n)==1) and width.min()>=1 and width.max()<=10)
    if ok:
        for size in np.unique(width):
            if size==1:continue
            rows=p[:-1][width==size,None]+np.arange(size)
            for low in range(0,len(rows),20000):
                clubs=v[rows[low:low+20000]]
                adj=np.any(table[clubs][:,:,:,None]==clubs[:,None,None,:],axis=2)
                adj|=np.eye(size,dtype=bool)
                if not np.all(adj.astype('i1')@adj.astype('i1')>0):ok=False;break
    return dict(passed=bool(ok),objective=float(len(width)))
