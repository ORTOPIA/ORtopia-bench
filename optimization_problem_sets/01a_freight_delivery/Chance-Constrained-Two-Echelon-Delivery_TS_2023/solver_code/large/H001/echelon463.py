"""Two-echelon elementary tours with an exact finite joint demand law and direct transfers."""
from itertools import combinations, permutations, product
from math import ceil

import numpy as np
from scipy import sparse
from scipy.spatial.distance import cdist
from core import csc_model




def largest_route(d,a):
    n=d['customers'];w=d['atoms'];required=d['success_atoms'];cap=d['second_capacity']
    D=a['demand'];mean=int(D[0].sum()//w)
    assert np.all(D.sum(axis=1)==w*mean)
    # Among w equiprobable atoms, each good load is <= capacity and every bad
    # load is <= k*max_demand. Summing all atom loads gives a rigorous k bound.
    top=min(n,required*cap//(w*mean-(w-required)*int(D.max())))
    for k in range(top,0,-1):
        for group in combinations(range(n),k):
            if np.count_nonzero(D[list(group)].sum(axis=0)<=cap)>=required:return k
    raise ValueError('No serviceable customer')


def first_patterns(d,a):
    n,ns=d['customers'],d['satellites'];theta=d['first_capacity']//d['second_capacity'];cost=a['distance']
    depot=n+ns;patterns=[];prices=[]
    for p in product(range(theta+1),repeat=ns):
        if not 0<sum(p)<=theta:continue
        sites=[n+i for i,v in enumerate(p) if v]
        if len(sites)==1:best=int(cost[depot,sites[0]])
        else:
            best=min(sum(int(cost[i,j]) for i,j in zip((depot,)+seq,seq+(depot,))) for seq in permutations(sites))
        patterns.append(p);prices.append(best)
    return np.array(patterns,dtype=np.int32),np.array(prices,dtype=float)


def structure(d,a):
    n,ns=d['customers'],d['satellites'];D=a['demand']
    return dict(multiple_satellites=bool(ns>=2),multiple_se_routes_per_trunk=bool(d['first_capacity']//d['second_capacity']>=2),
                at_least_three_customer_routes=bool(largest_route(d,a)>=3),
                nonidentical_joint_profiles=bool(len(np.unique(D,axis=0))>1),
                heterogeneous_road_distances=bool(np.ptp(a['distance'][:n,:n])>0))


def build(env,d,a):
    n,ns,w=d['customers'],d['satellites'],d['atoms'];D=a['demand'].astype(float)
    pats,price=first_patterns(d,a);k=largest_route(d,a);i,j=np.nonzero(~np.eye(n,dtype=bool));i=i.astype(np.int32);j=j.astype(np.int32)
    q=len(i);C=a['distance'];size=0
    def alloc(*shape):
        nonlocal size
        num=int(np.prod(shape));v=np.arange(size,size+num,dtype=np.int32).reshape(shape);size+=num;return v
    edges=alloc(ns,q);start=alloc(ns,n);end=alloc(ns,n);single=alloc(ns,n);load=alloc(n,w);fail=alloc(n,w);truck=alloc(len(pats))
    kind=np.full(size,b'B');kind[load]=b'C';kind[truck]=b'I'
    obj=np.zeros(size);obj[edges]=C[i,j];obj[start]=obj[end]=obj[single]=C[n:n+ns,:n];obj[truck]=price
    ub=np.ones(size);ub[load]=k*D.max(axis=0);ub[truck]=n
    rows=[];cols=[];values=[];senses=[];rhs=[];nr=0
    def row(shape,s,b=0):
        nonlocal nr
        if isinstance(shape,int):shape=(shape,)
        num=int(np.prod(shape));r=np.arange(nr,nr+num,dtype=np.int32).reshape(shape);nr+=num
        senses.append(np.full(num,s));rhs.append(np.broadcast_to(b,shape).ravel().astype(float,copy=False));return r
    def put(r,c,v=1.):
        r,c,v=np.broadcast_arrays(r,c,v)
        rows.append(r.ravel().astype(np.int32,copy=False));cols.append(c.ravel().astype(np.int32,copy=False));values.append(v.ravel().astype(float,copy=False))
    # Exactly one delivery per customer, with all legs on its chosen satellite's route.
    r=row(n,b'=',1);put(r,start);put(r,single);put(r[j],edges)
    r=row((ns,n),b'=');put(r,start);put(r,end,-1);put(r[:,j],edges);put(r[:,i],edges,-1)
    r=row((ns,n),b'<',1);put(r,start);put(r,end)
    # Price single-customer trips as the single undirected spoke in their edge set.
    # The remaining trips are paths of length >= 2. Positive load propagation excludes cycles.
    for h in range(w):
        M=k*float(D[:,h].max())
        r=row(q,b'<',M-D[j,h]);put(r,load[i,h]);put(r,load[j,h],-1);put(r,edges,M)
    r=row((n,w),b'<',d['second_capacity']);put(r,load);put(r,fail,-np.maximum(0,k*D.max(axis=0)-d['second_capacity']))
    r=row(n,b'<',w-d['success_atoms']);put(r[:,None],fail)
    # An integer pattern counts FE tours supplying its listed SE starts. Since trucks
    # carry full identical SE loads, these counts admit an exact direct-transfer assignment.
    r=row(ns,b'=');put(r[:,None],start);put(r[:,None],single)
    s,p=np.nonzero(pats.T);put(r[s],truck[p],-pats[p,s])
    r=row(1,b'>',ceil(n/(k*(d['first_capacity']//d['second_capacity']))));put(r,truck)
    lb=np.zeros(size);lb[load]=D
    mat=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,size))
    model=csc_model(env,mat,obj,np.concatenate(senses),np.concatenate(rhs),kind,ub,lb=lb)
    def read(v):
        s,e=np.nonzero(v[edges]>.5);b=v[kind!=b'C']
        return dict(arcs=np.stack((s,i[e],j[e])).astype(np.int32),starts=np.array(np.nonzero(v[start]>.5)),
                    ends=np.array(np.nonzero(v[end]>.5)),singletons=np.array(np.nonzero(v[single]>.5)),
                    trunks=np.rint(v[truck]).astype(int),integrality_error=np.array([np.max(np.abs(b-np.rint(b)))]))
    return model,None,read


def verify(d,arch,sol):
    n,ns=d['customers'],d['satellites'];D=arch['demand'];C=arch['distance'];pats,price=first_patterns(d,arch)
    arcs=[tuple(map(int,e)) for e in sol['arcs'].T];starts=[tuple(map(int,e)) for e in sol['starts'].T]
    ends=set(tuple(map(int,e)) for e in sol['ends'].T);singles=[tuple(map(int,e)) for e in sol['singletons'].T]
    tr=sol['trunks'];seen=set();used=set();routes=[];count=np.zeros(ns,dtype=int);cost=0
    valid=(float(sol['integrality_error'][0])<=1e-5 and len(tr)==len(pats) and np.all(tr>=0) and np.all(tr==np.rint(tr)))
    nxt={(s,i):j for s,i,j in arcs}
    for s,i in singles:
        if not 0<=s<ns or not 0<=i<n or i in seen:return dict(passed=False,objective=0.)
        seen.add(i);routes.append([i]);count[s]+=1;cost+=int(C[n+s,i])
    for s,first in starts:
        if not 0<=s<ns or not 0<=first<n:return dict(passed=False,objective=0.)
        seq=[];i=first
        while i not in seen and 0<=i<n:
            seq.append(i);seen.add(i)
            if (s,i) not in nxt:break
            j=nxt[s,i];used.add((s,i,j));i=j
        if len(seq)<2 or (s,seq[-1]) in nxt or (s,seq[-1]) not in ends:return dict(passed=False,objective=0.)
        ends.remove((s,seq[-1]));routes.append(seq);count[s]+=1
        cost+=int(C[n+s,first])+int(C[seq[-1],n+s])+sum(int(C[i,j]) for i,j in zip(seq,seq[1:]))
    good=[int(np.count_nonzero(D[r].sum(axis=0)<=d['second_capacity'])) for r in routes]
    valid=bool(valid and len(seen)==n and not ends and len(used)==len(arcs) and used==set(arcs) and
               np.array_equal(tr@pats,count) and good and min(good)>=d['success_atoms'] and
               tr.sum()>=ceil(n/(largest_route(d,arch)*(d['first_capacity']//d['second_capacity']))))
    return dict(passed=valid,objective=float(cost+tr@price),routes=len(routes),min_success_atoms=min(good,default=0),
                longest_route=max(map(len,routes),default=0),trunks=int(tr.sum()))
