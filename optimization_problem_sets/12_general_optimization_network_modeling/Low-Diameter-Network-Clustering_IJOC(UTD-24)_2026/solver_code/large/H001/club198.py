"""Complete set-partition model for induced 2-clubs in a connected graph."""
from functools import lru_cache
from itertools import combinations
from math import isqrt
import numpy as np
from scipy import sparse
from core import csc_model




def neighbors(d,a):
    n=d['vertices'];e=a['edges'];node=e.T.ravel();other=e[:,::-1].T.ravel()
    degree=np.bincount(node,minlength=n)
    ix=np.argsort(node,kind='stable');row=node[ix]
    slot=np.arange(len(row))-np.repeat(np.cumsum(degree)-degree,degree)
    table=np.full((n+1,3),n,dtype='i4');table[row,slot]=other[ix]
    return table


def structure(d,a):
    n=d['vertices'];e=a['edges'];table=neighbors(d,a);order=np.empty(n,dtype='i4')
    # Consecutive edges in the initial spanning cycle share their true endpoint.
    prev=np.roll(e[:n],1,axis=0);u=np.where((e[:n,0]==prev[:,0])|(e[:n,0]==prev[:,1]),e[:n,0],e[:n,1])
    order[u]=np.arange(n);span=np.abs(order[e[n:,0]]-order[e[n:,1]]);span=np.minimum(span,n-span)
    return dict(connected_spanning_cycle=bool(len(np.unique(u))==n and np.all(np.any(e[:n]==np.roll(u,-1)[:,None],axis=1))),
                heterogeneous_degrees=bool(np.any(table[:n,2]==n) and np.any(table[:n,2]!=n)),
                cycles_beyond_paths=bool(np.any(span==2) and np.any(span==4)),cross_region_edges=bool(np.max(span)>n//4))


@lru_cache(maxsize=32768)
def feasible_subsets(pair_masks):
    # Closed-neighborhood intersection inside each subset determines paths of length <=2.
    count=(1+isqrt(1+8*len(pair_masks)))//2
    pairs=list(combinations(range(count),2));by_size={}
    for mask in range(1,1<<count,2):
        if all(not(mask>>i&1 and mask>>j&1) or mask&common for (i,j),common in zip(pairs,pair_masks)):
            ix=[k for k in range(count) if mask>>k&1]
            by_size.setdefault(len(ix),[]).append(ix)
    return [(size,np.array(group,dtype='i4')) for size,group in by_size.items()]


def catalog(d,a,block=12000):
    table=neighbors(d,a);n=d['vertices']
    for low in range(0,n,block):
        root=np.arange(low,min(n,low+block),dtype='i4');by_size={}
        first=table[root];near=np.c_[first,table[first].reshape(len(root),-1)]
        near=np.sort(np.where(near>root[:,None],near,n),axis=1)
        near[:,1:]=np.where(near[:,1:]!=near[:,:-1],near[:,1:],n)
        near.sort(axis=1);degrees=np.sum(near!=n,axis=1)
        for width in np.unique(degrees):
            rows=np.flatnonzero(degrees==width);loc=np.c_[root[rows],near[rows,:width]]
            if width==0:
                by_size.setdefault(1,[]).append(loc)
                continue
            closed=np.zeros(loc.shape,dtype='u2');adjacent=table[loc]
            for j in range(width+1):
                adj=(adjacent==loc[:,j,None,None]).any(axis=2)|(loc==loc[:,j,None])
                closed|=adj.astype('u2')<<j
            ii,jj=np.triu_indices(width+1,1);common=closed[:,ii]&closed[:,jj]
            types,inverse=np.unique(common,axis=0,return_inverse=True);inverse=inverse.ravel()
            order=np.argsort(inverse,kind='stable');groups=np.split(order,np.cumsum(np.bincount(inverse))[:-1])
            for shape,group in zip(types,groups):
                sub=loc[group]
                for size,slots in feasible_subsets(tuple(map(int,shape))):
                    by_size.setdefault(size,[]).append(sub[:,slots].reshape(-1,size))
        for groups in by_size.values():yield np.concatenate(groups)


def build(env,d,a):
    n=d['vertices'];vertices=[];widths=[]
    for group in catalog(d,a):
        vertices.append(group.ravel());widths.append(np.full(len(group),group.shape[1],dtype='u1'))
    members=np.concatenate(vertices);width=np.concatenate(widths);del vertices,widths
    ptr=np.empty(len(width)+1,dtype='i4');ptr[0]=0;np.cumsum(width,out=ptr[1:])
    matrix=sparse.csc_matrix((np.ones(len(members)),members,ptr),shape=(n,len(width)))
    model=csc_model(env,matrix,np.ones(len(width)),np.full(n,b'='),np.ones(n),np.full(len(width),b'B'))
    model.Params.Method=1
    def reader(x):
        selected=np.flatnonzero(x>.5);length=width[selected]
        offsets=np.r_[0,np.cumsum(length,dtype='i4')]
        indices=np.repeat(ptr[selected]-offsets[:-1],length)+np.arange(offsets[-1],dtype='i4')
        return dict(offset=offsets,members=members[indices])
    return model,None,reader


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
