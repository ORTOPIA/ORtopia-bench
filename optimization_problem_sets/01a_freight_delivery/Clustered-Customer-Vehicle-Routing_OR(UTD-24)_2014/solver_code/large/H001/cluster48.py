"""Clustered VRP with exact intra-cluster paths, endpoint matching and load progression."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    g=a['group'];dem=np.bincount(g,weights=a['demand']).astype(int);m=d['vehicles'];Q=d['capacity']
    load=np.zeros(m,int)
    for q in np.sort(dem)[::-1]:load[load.argmin()]+=q
    return dict(pairwise_cluster_matching_impossible=bool(len(dem)>2*m),
                checked_feasible_packing=bool(load.max()<=Q),four_clusters_fit=bool(np.sort(dem)[:4].sum()<=Q),
                some_subsets_exceed_capacity=bool(np.sort(dem)[-min(6,len(dem)):].sum()>Q),
                endpoint_costs_heterogeneous=bool(np.unique(a['xy'],axis=0).shape[0]==len(g)),
                varying_cluster_sizes=bool(np.ptp(np.bincount(g))>0))


def arc_list(a):
    g=a['group'];xy=a['xy'];n=len(g);G=int(g.max())+1
    i,j=np.nonzero(g[:,None]!=g);i=i.astype('i4');j=j.astype('i4')
    src=np.r_[i,np.full(n,n,'i4'),np.arange(n,dtype='i4')]
    dst=np.r_[j,np.arange(n,dtype='i4'),np.full(n,n,'i4')]
    pt=np.vstack([xy,a['depot']]);cost=np.empty(len(src))
    for k in range(0,len(src),200000):
        s=slice(k,k+200000);cost[s]=np.linalg.norm(pt[src[s]]-pt[dst[s]],axis=1)
    entry=[];exit_=[];inside=[]
    for cluster in range(G):
        nodes=np.flatnonzero(g==cluster)
        for u in nodes:
            for v in nodes:
                if u==v:continue
                path=[u,*nodes[(nodes!=u)&(nodes!=v)],v]
                entry.append(u);exit_.append(v);inside.append(np.linalg.norm(np.diff(xy[path],axis=0),axis=1).sum())
    return src,dst,cost,np.array(entry,'i4'),np.array(exit_,'i4'),np.array(inside)


def build(env,d,a):
    g=a['group'];n=len(g);dem=np.bincount(g,weights=a['demand']);G=len(dem);Q=d['capacity']
    src,dst,cost,ent,ext,icost=arc_list(a);E=len(src);I=len(ent);pairs=G*(G-1)
    # Each between-cluster arc appears in exactly two endpoint balances and
    # one capacity implication. Depot arcs also enforce fleet size.
    nreal=E-2*n;row0=2*(n+1)+G
    def pair_index(u,v):return u*(G-1)+v-(v>u)
    pi=pair_index(g[src[:nreal]],g[dst[:nreal]])
    ptr=np.arange(nreal+1,dtype='i4')*3
    rr=np.column_stack((src[:nreal],n+1+dst[:nreal],row0+pi)).astype('i4').ravel()
    vv=np.empty(3*nreal);vv.reshape(-1,3)[:]=[1,1,Q]
    ptr=np.r_[ptr,ptr[-1]+2*np.arange(1,2*n+1,dtype='i4')]
    rr=np.r_[rr,np.column_stack((src[nreal:],n+1+dst[nreal:])).astype('i4').ravel()]
    vv=np.r_[vv,np.ones(4*n)]
    rows=row0+pairs
    outside=sparse.csc_matrix((vv,rr,ptr),shape=(rows,E))
    col=np.arange(I)
    path=sparse.coo_matrix((np.tile([-1.,-1.,1.],(I,1)).ravel(),(np.column_stack((ext,n+1+ent,2*(n+1)+g[ent])).ravel(),np.repeat(col,3))),shape=(rows,I))
    p,q=np.nonzero(~np.eye(G,dtype=bool));r=row0+np.arange(pairs)
    loads=sparse.coo_matrix((np.r_[np.ones(pairs),-np.ones(pairs)],(np.r_[r,r],np.r_[p,q])),shape=(rows,G))
    A=sparse.hstack((outside,path,loads),format='csc');rhs=np.r_[np.zeros(2*(n+1)),np.ones(G),Q-dem[q]]
    rhs[n]=rhs[2*n+1]=d['vehicles']
    cc=np.r_[cost,icost,np.zeros(G)];ty=np.r_[np.full(E+I,b'B'),np.full(G,b'C')]
    m=csc_model(env,A,cc,np.r_[np.full(row0,b'='),np.full(pairs,b'<')],rhs,ty,ub=np.r_[np.ones(E+I),np.full(G,Q)],lb=np.r_[np.zeros(E+I),dem]);m.Params.Method=1
    def read(raw):
        if np.max(np.abs(raw[:E+I]-np.rint(raw[:E+I])))>1.1e-5:raise ValueError('Fractional route')
        use=raw[:E]>.5;paths=raw[E:E+I]>.5
        return dict(source=src[use],target=dst[use],entry=ent[paths],exit=ext[paths])
    return m,None,read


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
