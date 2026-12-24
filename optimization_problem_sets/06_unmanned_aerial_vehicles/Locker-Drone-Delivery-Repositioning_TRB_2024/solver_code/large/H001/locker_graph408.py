"""Locker repositioning with labelled deliveries, two drones and physical schedule replay."""
from collections import defaultdict, deque
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components
from core import csc_model


def distances(d,a,i,j):
    delta=a['xy'][i]-a['xy'][j]
    return np.ceil(np.hypot(delta[...,0],delta[...,1])/d['coordinate_divisor']).astype('i8')

def components(n,edges):
    m=sparse.coo_matrix((np.ones(len(edges),dtype='i1'),(edges[:,0],edges[:,1])),shape=(n,n)).tocsr()
    return connected_components(m,directed=False)

def structure(d,a):
    xy=a['xy'];n=len(xy);tasks=a['tasks'];k,labels=components(n,tasks)
    ranges=[np.ptp(xy[labels==i],axis=0) for i in range(k)]
    degree=np.bincount(tasks[:,0],minlength=n)-np.bincount(tasks[:,1],minlength=n)
    return dict(noncollinear=bool(np.linalg.matrix_rank(xy-xy[0])==2),all_components_span_x_and_y=bool(np.all(np.array(ranges)>0)),
                disconnected_task_components=k>1,unbalanced_delivery_sites=bool(np.any(degree>0) and np.any(degree<0)),
                distinct_sites=len(np.unique(xy,axis=0))==n,labelled_deliveries=bool(np.all(tasks[:,0]!=tasks[:,1])),
                initially_parked_pair=bool(d['initial_drones']==2 and a['capacity'][0]>=2),all_sites_can_park=bool(np.all(a['capacity']>=1)))

def build(env,d,a):
    n=len(a['xy']);e=n*(n-1);tasks=a['tasks'];k,labels=components(n,tasks)
    idx=np.arange(e,dtype='i4');i=idx//(n-1);j=idx%(n-1);j+=(j>=i)
    def arc(s,t):return s*(n-1)+t-(t>s)
    reverse=arc(j,i)
    incidence=sparse.coo_matrix((np.tile([1.,-1.],e),(np.column_stack((i,j)).ravel(),np.repeat(idx,2))),shape=(n,e)).tocsr()
    degree=np.bincount(tasks[:,0],minlength=n)-np.bincount(tasks[:,1],minlength=n)
    stock=np.zeros(n);stock[0]=d['initial_drones']
    demand=np.zeros(n);demand[0]=k-1
    for group in range(k):
        if group!=labels[0]:demand[np.flatnonzero(labels==group)[0]]=-1
    capacity=sparse.coo_matrix((np.r_[np.ones(e),np.full(2*e,1-k)],(np.tile(idx,3),np.r_[idx+e,idx,reverse])),shape=(e,2*e))
    fixed=np.zeros(e)
    fixed[arc(tasks[:,0],tasks[:,1])]=k-1
    fixed[arc(tasks[:,1],tasks[:,0])]=k-1
    zero=sparse.csr_matrix((n,e))
    matrix=sparse.vstack((sparse.hstack((incidence,zero)),sparse.hstack((incidence,zero)),sparse.hstack((zero,incidence)),capacity),format='csc')
    model=csc_model(env,matrix,np.r_[distances(d,a,i,j),np.zeros(e)],
                    np.r_[np.full(n,b'<'),np.full(n,b'>'),np.full(n,b'='),np.full(e,b'<')],
                    np.r_[stock-degree,stock-a['capacity']-degree,demand,fixed],np.r_[np.full(e,b'I'),np.full(e,b'C')])
    model.Params.Method=1
    def read(x):
        counts=np.rint(x[:e]).astype('i8')
        ids=np.flatnonzero(counts)
        return schedule(d,a,np.column_stack((i[ids],j[ids],counts[ids])))
    return model,None,read

def schedule(d,a,empties):
    tasks=a['tasks'];n=len(a['capacity'])
    legs=[(int(s),int(t),tid) for tid,(s,t) in enumerate(tasks)]
    for s,t,num in empties:
        legs.extend([(int(s),int(t),-1)]*int(num))
    tail=np.fromiter((e[0] for e in legs),int);head=np.fromiter((e[1] for e in legs),int)
    final=np.bincount(head,minlength=n)-np.bincount(tail,minlength=n)
    final[0]+=2
    if np.any(final<0) or np.any(final>a['capacity']):raise ValueError('Invalid terminal parking')
    ends=np.repeat(np.arange(n),final)
    adj=defaultdict(list)
    for eid,(s,t,_) in enumerate(legs):adj[s].append((t,eid))
    remaining=set(range(len(legs)))
    def path_to(target):
        parent={0:None};queue=deque([0])
        while target not in parent and queue:
            for t,eid in adj[queue.popleft()]:
                if eid in remaining and t not in parent:
                    parent[t]=eid;queue.append(t)
        if target not in parent:raise ValueError('Missing directed terminal path')
        path=[]
        while target:
            eid=parent[target];path.append(eid);target=legs[eid][0]
        remaining.difference_update(path)
        return path[::-1]
    first,second=(path_to(int(t)) for t in ends)
    def sites(path):return [0]+[legs[eid][1] for eid in path]
    v,w=sites(first),sites(second)
    if ends[0]!=ends[1] and ends[0] in w and ends[1] in v:
        i=v.index(ends[1]);j=w.index(ends[0])
        remaining.update(first[i:]);remaining.update(second[j:])
        first,second=first[:i],second[:j]
    if sites(first)[-1] in sites(second) and a['capacity'][sites(first)[-1]]==1:first,second=second,first
    # After removing two root-to-terminal paths, every residual component is
    # Eulerian. Attach all cycles touching the first path before parking drone 0.
    residues=sorted(remaining);_,labels=components(n,np.column_stack((tail[residues],head[residues])))
    with_first=set(labels[sites(first)])
    for eid in residues:
        (first if labels[legs[eid][0]] in with_first else second).append(eid)
    def euler(ids):
        nxt=defaultdict(list)
        for eid in ids:nxt[legs[eid][0]].append(eid)
        vertices=[0];trail=[];stack=[]
        while vertices:
            if nxt[vertices[-1]]:
                edge=nxt[vertices[-1]].pop();vertices.append(legs[edge][1]);stack.append(edge)
            else:
                vertices.pop()
                if stack:trail.append(stack.pop())
        if len(trail)!=len(ids):raise ValueError('Disconnected deliveries')
        return reversed(trail)
    roster=np.array([(drone,*legs[eid]) for drone,ids in enumerate((first,second)) for eid in euler(ids)],dtype='i8')
    times=[];clock=0.
    for _,s,t,task in roster:
        load=d['loading_seconds'] if task>=0 else 0
        ready=max(clock,float(a['release'][task]) if task>=0 else 0)
        clock=ready+2*load+distances(d,a,s,t)/d['speed_mps']
        times.append((ready,clock))
    return dict(legs=roster,times=np.array(times))

def verify(d,a,s):
    legs=s['legs'];times=s['times'];tasks=a['tasks'];n=len(a['xy'])
    parked=np.zeros(n,dtype='i4');parked[0]=2;location=[0,0]
    seen=np.zeros(len(tasks),dtype=bool);clock=0.;objective=0
    if times.shape!=(len(legs),2) or not np.all(np.isfinite(times)):return dict(passed=False,objective=0.)
    for (drone,i,j,t),stamp in zip(legs,times):
        if not (drone in (0,1) and 0<=i<n and 0<=j<n and i!=j and location[drone]==i and parked[j]<a['capacity'][j]):
            return dict(passed=False,objective=0.)
        if t>=0:
            if t>=len(tasks) or seen[t] or tuple(tasks[t])!=(i,j):return dict(passed=False,objective=0.)
            seen[t]=True;load=d['loading_seconds'];release=a['release'][t]
        else:
            if t!=-1:return dict(passed=False,objective=0.)
            load=release=0
        delta=a['xy'][i]-a['xy'][j]
        distance=int(np.ceil(np.linalg.norm(delta)/d['coordinate_divisor']))
        ready=max(clock,release);clock=ready+2*load+distance/d['speed_mps']
        if max(abs(stamp[0]-ready),abs(stamp[1]-clock))>1e-5:return dict(passed=False,objective=0.)
        if t<0:objective+=distance
        parked[i]-=1;parked[j]+=1;location[drone]=j
    return dict(passed=bool(np.all(seen)),objective=float(objective),scheduled_legs=len(legs),served_tasks=int(seen.sum()))
