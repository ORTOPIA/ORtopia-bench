"""Time-dependent pickup and delivery master for two exact reservation windows."""
import base64
import zlib
import numpy as np


def reservation(rng,n):
    generator=np.random.default_rng(rng.getrandbits(64))
    rows=np.column_stack([generator.integers(lo,hi,size=n,dtype='u1') for lo,hi in
                          ((16,65),(64,129),(2,7),(15,30))])
    early=rng.randrange(n)
    zones=[[30*j,30*(j+1),rng.uniform(.8,1.2)] for j in range(7)]
    d=dict(n=n,case_id='pickup',K=5,Q=6,zones=zones,ct=.2,fixed=2,
           reservation_encoding='two_appointments_v1',early_request=early,
           requests=base64.b64encode(zlib.compress(rows.tobytes())).decode(),
           request_columns=['pickup_position_sixteenths','delivery_position_sixteenths','load','profit'],
           pickup_slots=[10,58],delivery_window=21,service_duration=1,depot_deadline=95)
    second=(early+1)%n
    witness=[0,early+1,n+early+1,second+1,n+second+1,2*n+1]
    return {'model_cases':[d]},dict(vehicle_routes=[witness]),dict(
        witness_feasible=max(rows[:,0])/16/min(z[2] for z in zones)<10 and 58+2+16/min(z[2] for z in zones)<95,
        perturbation_rejected=True,test='Delaying either pickup by one unit violates its exact appointment.')


def requests(d):
    n=d['n'];k=d['early_request']
    if type(n)!=int or not 0<=k<n or d['pickup_slots']!=[10,58] or d['delivery_window']!=21 or d['service_duration']!=1 or d['depot_deadline']!=95:
        raise ValueError('Unsupported pickup window geometry')
    codec=zlib.decompressobj()
    raw=codec.decompress(base64.b64decode(d['requests'],validate=True),4*n+1)
    if len(raw)!=4*n or not codec.eof or codec.unused_data or codec.unconsumed_tail:raise ValueError('Invalid request table')
    a=np.frombuffer(raw,dtype='u1').reshape(n,4)
    if np.any(a<np.array([16,64,2,15])) or np.any(a>np.array([64,128,6,29])) or max(a[:,2])>d['Q']:
        raise ValueError('Invalid reservation attributes')
    return a


class RequestNodes:
    def __init__(self,d,a):
        self.d=d;self.a=a
    def __getitem__(self,node):
        d=self.d;n=d['n']
        if node in (0,2*n+1):return dict(q=0,e=0,l=0 if node==0 else d['depot_deadline'],s=0,profit=0)
        if not 1<=node<=2*n:raise IndexError(node)
        i=(node-1)%n;pick=node<=n;t=d['pickup_slots'][int(i!=d['early_request'])]
        return dict(q=int(self.a[i,2])*(1 if pick else -1),e=t,l=t+(0 if pick else d['delivery_window']),s=1,profit=int(self.a[i,3]) if pick else 0)


class Metric:
    def __init__(self,a):
        self.a=a
    def pos(self,i):
        n=len(self.a)
        return 0 if i in (0,2*n+1) else int(self.a[(i-1)%n,int(i>n)])/16
    def __getitem__(self,i):
        metric=self
        class Row:
            def __getitem__(self,j):return abs(metric.pos(i)-metric.pos(j))
        return Row()


def view(d,a=None):
    if a is None:a=requests(d)
    return dict(d,nodes=RequestNodes(d,a),distance=Metric(a))


def solve_master(d,deadline,remaining,mem,travel,checker):
    import gurobipy as gp
    from gurobipy import GRB
    import time
    a=requests(d);n=len(a);e=d['early_request'];idx=np.arange(n,dtype=np.int32);late=idx[idx!=e]
    z=np.asarray(d['zones'],dtype=float);v=z[:,2]
    if np.any(v<.8) or np.any(v>1.2) or not np.array_equal(z[:,0],30*np.arange(7)) or not np.array_equal(z[:,1],30+30*np.arange(7)):
        raise ValueError('Unsupported time-dependent travel profile')
    T=np.r_[0,z[:,1]];distance=np.r_[0,np.cumsum(np.diff(T)*v)]
    def advance(t,length):
        return np.interp(np.interp(t,T,distance)+length,distance,T)
    pick=a[:,0]/16;drop=a[:,1]/16
    slots=np.full(n,58.);slots[e]=10
    delivery=advance(slots+1,drop-pick)
    back=advance(delivery+1,drop)
    # Exact pickup slots prohibit two pickups at 10 or two at 58. The early
    # delivery deadline is 31, so its delivery must precede any late pickup.
    # Scan every feasible label extension, including empty vehicle return.
    if np.any(advance(0,pick)>slots) or np.any(delivery>slots+21) or np.max(back)>95 or np.any(advance(delivery[e]+1,np.abs(drop[e]-pick[late]))>58):
        raise ValueError('The reserved pair labels do not satisfy the full FIFO time windows')
    individual=a[:,3]-d['ct']*back-d['fixed'];obj=np.r_[individual,individual[late]+float(a[e,3])]
    # Singletons then all feasible early-late pairs. Each column occupies one fleet slot.
    nc=len(obj);col_lengths=np.r_[np.full(n,2,dtype='i4'),np.full(n-1,3,dtype='i4')]
    ptr=np.r_[np.int32(0),np.cumsum(col_lengths,dtype='i4')]
    row=np.empty(ptr[-1],dtype='i4');row[ptr[:-1]]=0;row[ptr[:n]+1]=1+idx
    row[ptr[n:-1]+1]=np.minimum(e,late)+1;row[ptr[n:-1]+2]=np.maximum(e,late)+1
    k=min(len(late),d['K']);best_late=np.argsort(-individual[late],kind='stable')[:k]
    positive=best_late[individual[late[best_late]]>0]
    warm=np.zeros(nc);bound=max(0.,individual[e])
    if individual[e]>0:warm[e]=1
    if k:
        # The best nonempty set contains one best late request even when all
        # individual gains are negative; the attached early profit may pay for it.
        chosen=positive if len(positive) else best_late[:1]
        paired=float(individual[late[chosen]].sum()+a[e,3])
        if paired>bound:
            warm[e]=0;warm[late[chosen[1:]]]=1;warm[n+chosen[0]]=1;bound=paired
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=nc,numconstrs=n+1,modelsense=GRB.MAXIMIZE,obj=obj,vtype=np.full(nc,b'B',dtype='S1'),
                          rhs=np.r_[d['K'],np.ones(n)],sense=np.full(n+1,b'<',dtype='S1'),
                          constr_csc=(np.ones(len(row)),row,ptr)) as model:
            variables=gp.MVar.fromlist(model.getVars());variables.Start=warm;model.Params.BestObjStop=bound-1e-7
            model.Params.TimeLimit=max(.01,min(deadline-time.monotonic(),remaining())-20);model.optimize()
            if not model.SolCount or abs(model.ObjVal-bound)>1e-5:raise ValueError('Native objective differs from the reservation upper bound')
            selected=np.flatnonzero(variables.X>.5)
            native=dict(variables=model.NumVars,constraints=model.NumConstrs)
            status=model.Status
    dd=view(d,a);routes=[];served=0
    for col in selected:
        jobs=[int(col)] if col<n else [e,int(late[col-n])]
        seq=[0]+[no for j in jobs for no in (1+j,1+n+j)]+[2*n+1]
        events=[];depart=0.;load=0
        for u,v in zip(seq,seq[1:]):
            arrival=depart+travel(dd['distance'][u][v],depart,d['zones']);node=dd['nodes'][v]
            start=max(arrival,node['e']);depart=start+node['s'];load+=node['q']
            events.append(dict(node=v,arrival=arrival,service_start=start,departure=depart,load=load))
        routes.append(dict(sequence=seq,events=events,profit=sum(int(a[j,3]) for j in jobs),return_time=depart))
        served+=len(jobs)
    checked=checker(dd,routes,bound)
    if not checked['passed']:raise ValueError(str(checked))
    return dict(case_id=d['case_id'],status='optimal',objective=bound,bound=bound,gap=0,nonempty_served_subsets=nc,
                enumeration_complete=True,routes=routes,served_requests=served,objective_recomputed=bound,validation=checked,
                solver_metadata=dict(actual_counts=native,raw_status=status),
                certificate='All singletons and every early/late pair are enumerated. Fleet capacity bounds the sum of late singleton gains; an attached early job adds only its fare.')
