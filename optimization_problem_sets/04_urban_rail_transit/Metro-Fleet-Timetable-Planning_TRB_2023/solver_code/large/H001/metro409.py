"""Rolling fleet allocation and a time-expanded metro timetable."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    target=a['target'];H=d['horizon'];fleet_lb=np.ceil(2*target.sum(axis=1)*a['ride']/H)
    return dict(different_line_calendars=bool(len(np.unique(target,axis=0))==len(target)),
                time_varying_service=bool(np.any(np.ptp(target,axis=1)>0)),
                one_train_per_line_insufficient=bool(np.any(fleet_lb>1)),
                depots_compete_for_service=bool(fleet_lb.sum()>a['depot_capacity'].sum()),
                positive_weight_on_fleet_and_unmet_targets=bool(d['fleet_weight']*d['fleet_price']>0 and d['service_weight']>0))


def arcs(d,a,l):
    H=d['horizon'];Hs=d['service_end'];r=int(a['ride'][l]);u=int(a['turn'][l]);e=int(a['access'][l])
    # States 0..3 are up-origin, up-destination, down-origin, down-destination.
    # States 4 and 5 are the two depots. Kind 1/2 denotes the two services.
    templates=[(i,i,1,H,0) for i in range(4)]
    templates.extend([(0,1,r,Hs,1),(2,3,r,Hs,2),(1,2,u,H,0),(3,0,u,H,0),
                     (4,0,e,Hs,0),(5,2,e,Hs,0),(3,4,e,H,0),(1,5,e,H,0)])
    result=[]
    for src,dst,dur,stop,kind in templates:
        t=np.arange(min(stop,H+1-dur),dtype='i4')
        result.append(np.column_stack((np.full_like(t,src),np.full_like(t,dst),t,t+dur,np.full_like(t,kind))))
    return np.concatenate(result).T


def line_model(d,a,l):
    H=d['horizon'];Hs=d['service_end'];P=d['period'];K=len(a['target'][l]);head=int(a['headway'][l])
    src,dst,start,end,kind=arcs(d,a,l);E=len(kind);ar=np.arange(E)
    allocation=E+np.arange(2);stock=E+2+np.arange(2*(H+1)).reshape(2,H+1)
    dev=stock.max()+1+np.arange(2*K).reshape(2,K);nv=int(dev.max()+1)
    # Station conservation, depot balances, final stock, headway, target +/-.
    station=4*(H+1);balance=station+np.arange(2*(H+1)).reshape(2,H+1)
    final=int(balance.max()+1)+np.arange(2);sep=int(final.max()+1)+np.arange(2*(Hs-1)).reshape(2,Hs-1)
    targets=int(sep.max()+1)+np.arange(4*K).reshape(2,2,K);nr=int(targets.max()+1)
    ri=[];ci=[];vals=[]
    def add(row,col,val):
        rr,cc=np.broadcast_arrays(row,col);ri.append(rr.ravel());ci.append(cc.ravel());vals.append(np.broadcast_to(val,rr.shape).ravel())
    for st,time,sign in [(src,start,1),(dst,end,-1)]:
        at=st<4;add(st[at]*(H+1)+time[at],ar[at],sign)
        away=~at;add(balance[st[away]-4,time[away]],ar[away],sign)
    add(balance,stock,1);add(balance[:,1:],stock[:,:-1],-1);add(balance[:,0],allocation,-1)
    add(final,stock[:,-1],1);add(final,allocation,-1)
    rhs=np.zeros(nr);sense=np.full(nr,b'=');sense[sep]=b'<';rhs[sep]=1
    sense[targets]=b'<'
    for direction in range(2):
        ids=ar[kind==direction+1];times=start[ids]
        for back in range(head):
            t=times-back;use=(t>=0)&(t<Hs-1);add(sep[direction,t[use]],ids[use],1)
        for side,sign in enumerate([1,-1]):
            rows=targets[side,direction]
            add(rows[times//P],ids,sign);add(rows,dev[direction],-1);rhs[rows]=sign*a['target'][l]
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(ri),np.concatenate(ci))),shape=(nr,nv)).tocsr()
    # Headway windows with a single candidate service are already arc bounds.
    keep=np.ones(nr,dtype=bool);keep[sep]=np.diff(mat.indptr)[sep]>1
    cost=np.zeros(nv);cost[allocation]=d['fleet_weight']*d['fleet_price'];cost[dev]=d['service_weight']
    ty=np.full(nv,b'C');ty[:E]=b'B';ty[allocation]=b'I'
    ub=np.full(nv,1e100);ub[:E]=1;ub[allocation]=a['depot_capacity']
    return mat[keep],rhs[keep],sense[keep],cost,ty,ub,E


def build(env,d,a):
    parts=[line_model(d,a,l) for l in range(len(a['ride']))]
    mats,rhs,sense,cost,types,upper,edges=zip(*parts)
    offsets=np.cumsum([0]+[mat.shape[1] for mat in mats]);n=offsets[-1]
    rcols=offsets[:-1]+edges
    pooled=sparse.coo_matrix((np.ones(2*len(edges)),(np.repeat([0,1],len(edges)),np.r_[rcols,rcols+1])),shape=(2,n))
    mat=sparse.vstack((sparse.block_diag(mats,format='csr'),pooled),format='csr')
    model=csc_model(env,mat,np.concatenate(cost),np.r_[np.concatenate(sense),np.full(2,b'<')],np.r_[np.concatenate(rhs),a['depot_capacity']],np.concatenate(types),ub=np.concatenate(upper))
    model.Params.Method=1
    K=a['target'].shape[1]
    def reader(raw):
        decisions=[];alloc=[];deviation=[]
        for l,E in enumerate(edges):
            block=raw[offsets[l]:offsets[l+1]];iv=block[:E+2]
            if np.max(np.abs(iv-np.rint(iv)))>1.1e-5:raise ValueError('Fractional arc or allocation')
            decisions.append(iv[:E]>.5);alloc.append(np.rint(iv[-2:]).astype('i4'));deviation.append(block[-2*K:].reshape(2,K))
        return dict(arc=np.concatenate(decisions),allocation=np.array(alloc),deviation=np.array(deviation))
    return model,None,reader


def verify(d,a,s):
    H=d['horizon'];P=d['period'];K=a['target'].shape[1];r=s['allocation'];phi=s['deviation'];off=0
    ok=np.all(r>=0) and np.all(r.sum(axis=0)<=a['depot_capacity']) and np.min(phi)>=-1e-6
    physical_deviation=0
    for l in range(len(r)):
        data=arcs(d,a,l);used=s['arc'][off:off+data.shape[1]];off+=len(used)
        src,dst,start,end,kind=data[:,used]
        for st in range(4):
            at=np.bincount(start[src==st],minlength=H+1);into=np.bincount(end[dst==st],minlength=H+1);ok=ok and np.array_equal(at,into)
        for depot in range(2):
            outings=np.bincount(start[src==4+depot],minlength=H+1);returns=np.bincount(end[dst==4+depot],minlength=H+1)
            needed=np.cumsum(outings-returns);ok=ok and needed.max()<=r[l,depot] and needed[-1]==0
        for i in range(2):
            st=np.sort(start[kind==i+1]);arr=np.sort(end[kind==i+1])
            ok=ok and np.all(np.diff(st)>=a['headway'][l]) and np.all(np.diff(arr)>=a['headway'][l])
            deviation=np.abs(np.bincount(st//P,minlength=K)-a['target'][l]);physical_deviation+=deviation.sum()
            ok=ok and np.all(phi[l,i]>=deviation-1e-5)
    val=r.sum()*d['fleet_price']*d['fleet_weight']+phi.sum()*d['service_weight']
    return dict(passed=bool(ok and off==len(s['arc'])),objective=float(val),fleet=int(r.sum()),service_count_absolute_deviation=int(physical_deviation))
