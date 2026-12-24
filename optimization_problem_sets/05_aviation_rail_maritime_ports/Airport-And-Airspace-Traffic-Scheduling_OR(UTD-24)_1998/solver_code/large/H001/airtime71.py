"""Time-window TFMP with airport slots, sector occupancy and linked aircraft legs."""
import numpy as np
from scipy import sparse
from core import csc_model




def usage(a,times):
    airports=a['airports'];sectors=a['sectors']
    departures=np.zeros_like(a['depart_cap']);arrivals=np.zeros_like(a['arrive_cap'])
    occupancy=np.zeros_like(a['sector_cap'])
    np.add.at(departures,(airports[:,0],times[:,0]),1)
    np.add.at(arrivals,(airports[:,1],times[:,3]),1)
    for leg in (1,2):
        idx=sectors[:,leg-1]
        np.add.at(occupancy,(idx,times[:,leg]),1)
        np.add.at(occupancy,(idx,times[:,leg+1]),-1)
    return departures,arrivals,occupancy.cumsum(axis=1)


def structure(d,a):
    base=a['base'];pr,nx=a['previous'],a['next']
    dep,arr,sec=usage(a,base)
    return dict(on_time_schedule_infeasible=bool(np.any(dep>a['depart_cap']) or np.any(arr>a['arrive_cap']) or np.any(sec>a['sector_cap'])
                                                or np.any(base[pr,-1]+a['turn'][pr]>base[nx,0])),
                linked_aircraft_require_delay=bool(np.any(base[pr,-1]+a['turn'][pr]>base[nx,0])),
                consistent_aircraft_connections=bool(np.all(a['airports'][pr,1]==a['airports'][nx,0])),
                varying_cost_of_delay=bool(np.ptp(a['ground'])>0 and np.all(a['air']>a['ground'])),
                shared_sectors=bool(np.unique(a['sectors'],return_counts=True)[1].max()>1),
                separate_airport_calendars=bool(np.any(a['depart_cap']!=a['arrive_cap'])),
                positive_traversal_windows=bool(np.all(np.diff(base,axis=1)>0) and np.max(base)+d['width']<a['depart_cap'].shape[1]))


def build(env,d,a):
    base=a['base'];n=len(base);w=d['width']; air,horizon=a['depart_cap'].shape
    ids=np.arange(n*4*w,dtype='i4').reshape(n,4,w);size=ids.size
    delta=np.arange(w,dtype='i4'); times=base[:,:,None]+delta
    capacity=np.vstack((a['depart_cap'],a['arrive_cap'],a['sector_cap'])).copy()
    rr,cc,vv=[],[],[]
    def calendar(resource,time,which,sign):
        row=(resource[:,None]*horizon+time).ravel()
        rr.append(row.astype('i4'));cc.append(which.ravel());vv.append(np.full(row.size,sign,dtype='i1'))
    for loc,offset,leg in [(0,0,0),(1,air,3)]:
        res=offset+a['airports'][:,loc]
        calendar(res,times[:,leg],ids[:,leg],1);calendar(res,times[:,leg]+1,ids[:,leg],-1)
        np.add.at(capacity,(res,base[:,leg]+w),-1)
    adjustments=np.zeros_like(a['sector_cap'])
    for leg in (1,2):
        res=a['sectors'][:,leg-1];calendar(2*air+res,times[:,leg],ids[:,leg],1)
        calendar(2*air+res,times[:,leg+1],ids[:,leg+1],-1)
        np.add.at(adjustments,(res,base[:,leg]+w),1)
        np.add.at(adjustments,(res,base[:,leg+1]+w),-1)
    capacity[2*air:]-=adjustments.cumsum(axis=1)
    cap=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(capacity.size,size)).tocsr()
    cap.eliminate_zeros();used=(np.diff(cap.indptr)!=0)|(capacity.ravel()<0)
    blocks=[cap[used]]; limit=[capacity.ravel()[used]]
    def pair_constraint(left,right):
        aidx=left.ravel();bidx=right.ravel();r=np.arange(len(aidx),dtype='i4')
        ii=np.r_[r,r];jj=np.r_[aidx,bidx];vv=np.r_[np.ones(len(r),dtype='i1'),-np.ones(len(r),dtype='i1')]
        return sparse.coo_matrix((vv,(ii,jj)),shape=(len(r),size)).tocsr()
    for left,right in [(ids[:,:,:-1],ids[:,:,1:]),(ids[:,1:,:],ids[:,:-1,:])]:
        rows=pair_constraint(left,right);blocks.append(rows);limit.append(np.zeros(rows.shape[0]))
    prev,nex=a['previous'],a['next']
    slack=base[nex,0]-base[prev,3]-a['turn'][prev]
    # A forced-one boundary of the following leg can also bind the previous leg.
    early,late=np.broadcast_arrays(np.arange(w+1)[None,:],slack[:,None]+np.arange(w+1))
    i,t=np.nonzero(late<w);v=late[i,t];left=t<w;right=v>=0
    r=np.arange(len(i),dtype='i4')
    conn=sparse.coo_matrix((np.r_[np.ones(left.sum()),-np.ones(right.sum())],
          (np.r_[r[left],r[right]],np.r_[ids[nex[i[left]],0,t[left]],ids[prev[i[right]],3,v[right]]])),shape=(len(i),size)).tocsr()
    blocks.append(conn);limit.append(-(~left).astype(float))
    cost=np.zeros_like(ids,dtype=float); cost[:,0,:]=(a['air']-a['ground'])[:,None];cost[:,3,:]=-a['air'][:,None]
    mat=sparse.vstack(blocks,format='csr')
    model=csc_model(env,mat,cost.ravel(),np.full(mat.shape[0],b'<'),np.concatenate(limit),np.full(size,b'B'))
    model.ObjCon=float(w*a['ground'].sum());model.Params.Method=1
    def reader(raw):
        b=raw.reshape(n,4,w)>.5
        if np.any(b[:,:,:-1]>b[:,:,1:]) or np.max(np.abs(raw-np.rint(raw)))>1.1e-5:raise ValueError('Invalid cumulative flight calendar')
        return dict(times=(base+w-b.sum(axis=2)).astype('i4'))
    return model,None,reader


def verify(d,a,sol):
    t=sol['times'];base=a['base'];shift=t-base
    if np.any((shift<0)|(shift>d['width'])):return dict(passed=False,objective=0.)
    prev,nex=a['previous'],a['next'];dep,arr,sec=usage(a,t)
    ok=(np.all(np.diff(shift,axis=1)>=0) and np.all(t[prev,-1]+a['turn'][prev]<=t[nex,0])
        and np.all(dep<=a['depart_cap']) and np.all(arr<=a['arrive_cap']) and np.all(sec<=a['sector_cap']))
    ground=shift[:,0];air=shift[:,-1]-ground
    return dict(passed=bool(ok),objective=float(ground@a['ground']+air@a['air']),ground_delay_slots=int(ground.sum()),airborne_delay_slots=int(air.sum()))
