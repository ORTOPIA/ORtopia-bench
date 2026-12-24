"""Finite-horizon train formation, timetable, depot inventory and OD boarding."""
import numpy as np
from scipy import sparse
from core import csc_model




def arrivals(d, rates, t):
    length=d['period_length']
    return (rates * np.clip(np.asarray(t)[...,None] - length*np.arange(rates.shape[-1]), 0, length)).sum(axis=-1)


def structure(d,a):
    origin=a['origin']
    bound=0.
    for direction in range(2):
        earliest=1+d['dwell']+np.r_[0,np.cumsum(a['duration'][direction,:-1])]
        values=arrivals(d,a['rate'][direction],earliest[origin])
        bound=max(bound,(np.bincount(origin,weights=values)-2*d['unit_capacity']).max())
    return dict(positive_unavoidable_first_service_backlog=bool(bound>0),
                meaningful_vehicle_reuse=bool(any(2*np.sum(a['direction']==j)>a['initial'][j] for j in (0,1))),
                opposing_single_track_conflicts=bool(len(a['single']) and len(np.unique(a['direction']))==2),
                formation_changes_running_time=bool(np.any(a['extra'])),
                time_varying_distinct_od_flows=bool(np.all(np.ptp(a['rate'],axis=2)>0)
                    and np.unique(a['rate'][:,:,0]).size == a['rate'][:,:,0].size))


def build(env,d,a):
    dr=a['direction'];nk=len(dr)
    ns=a['duration'].shape[1];o=a['origin'];v=a['dest'];od=len(o)
    periods=a['rate'].shape[-1];H=d['horizon'];L=d['period_length']
    before=np.column_stack((np.zeros(2,dtype=int),np.cumsum(a['duration'][:,:-1],axis=1)))
    change=np.column_stack((np.zeros(2,dtype=int),np.cumsum(a['extra'][:,:-1],axis=1)))
    duration=a['duration'][dr];extra=a['extra'][dr];offset=before[dr];shift=change[dr]
    dirs=[np.flatnonzero(dr==j) for j in (0,1)]
    previous=np.full(nk,-1,dtype=int)
    for seq in dirs:
        previous[seq[1:]]=seq[:-1]
    pos=0
    def block(shape):
        nonlocal pos
        count=int(np.prod(shape))
        pos+=count
        return np.arange(pos-count,pos,dtype='i4').reshape(shape)
    start=block(nk); formation=block(nk)
    meetings=[(i,j,e,ns-2-e) for i in dirs[0] for j in dirs[1] for e in a['single']]
    order=block(len(meetings))
    pairs=[(i,j) for i in range(nk) for j in dirs[1-dr[i]]]
    returned=block(len(pairs));returned_extra=block(len(pairs))
    hinges=(nk,ns-1,periods-1)
    period=block(hinges);late=block(hinges)
    cumulative=block((nk,od));load=block((nk,ns-1))
    nvar=pos
    rows=[];cols=[];values=[];signs=[];rhs=[];nr=0
    def add(n,sign,b,terms):
        nonlocal nr
        for row,col,value in terms:
            # Broadcast row groups before advancing the global offset.
            ri,ci,cv=np.broadcast_arrays(row,col,value)
            rows.append(nr+ri.ravel());cols.append(ci.ravel());values.append(cv.ravel())
        rhs.append(np.broadcast_to(b,n).ravel());signs.append(np.full(n,sign));nr+=n
    def one(sign,b,terms):
        add(1,sign,b,[(0,j,z) for j,z in terms])
    big=H+d['couple']+d['decouple']+d['turnaround']+6
    for i in range(nk):
        one(b'<',H-duration[i].sum(),[(start[i],1.),(formation[i],extra[i].sum())])
        j=previous[i]
        if j>=0:
            # The supplied OD order fixes each same-direction pair. Nearest
            # consecutive services suffice for all same-direction block pairs.
            for e in range(ns):
                one(b'>',offset[j,e]+duration[j,e]+d['headway']-offset[i,e],
                    [(start[i],1.),(formation[i],shift[i,e]),(start[j],-1.),(formation[j],-shift[j,e]-extra[j,e])])
    for t,(i,j,e,f) in enumerate(meetings):
        one(b'>',offset[i,e]+duration[i,e]+d['headway']-offset[j,f]-big,
            [(start[j],1.),(formation[j],shift[j,f]),(start[i],-1.),(formation[i],-shift[i,e]-extra[i,e]),(order[t],-big)])
        one(b'>',offset[j,f]+duration[j,f]+d['headway']-offset[i,e],
            [(start[i],1.),(formation[i],shift[i,e]),(start[j],-1.),(formation[j],-shift[j,f]-extra[j,f]),(order[t],big)])
    for t,(i,j) in enumerate(pairs):
        gap=[(start[j],1.),(start[i],-1.),(formation[j],shift[j,-1]+d['decouple']),(formation[i],d['couple'])]
        const=offset[j,-1]+d['turnaround']
        one(b'>',-const,gap+[(returned[t],big)])
        one(b'<',big-const,gap+[(returned[t],big)])
        one(b'<',0.,[(returned_extra[t],1.),(returned[t],-1.)])
        one(b'<',0.,[(returned_extra[t],1.),(formation[j],-1.)])
        one(b'>',-1.,[(returned_extra[t],1.),(returned[t],-1.),(formation[j],-1.)])
    for i in range(nk):
        prior=dirs[dr[i]][dirs[dr[i]]<i]
        terms=[(formation[i],1.)]+[(formation[j],1.) for j in prior]
        for t,(train,_) in enumerate(pairs):
            if train==i:
                terms += [(returned[t],-1.),(returned_extra[t],-1.)]
        one(b'<',a['initial'][dr[i]]-1-len(prior),terms)
    # Exact positive-part form of the paper's piecewise arrival integral.
    # late=max(t_at_station+dwell-p*L,0) for each internal breakpoint.
    hidx=np.arange(late.size,dtype='i4').reshape(hinges)
    constant=offset[:,:-1,None]+d['dwell']-L*np.arange(1,periods)[None,None,:]
    time_terms=[(hidx,start[:,None,None],-1.),(hidx,formation[:,None,None],-shift[:,:-1,None])]
    add(late.size,b'>',constant.ravel(),[(hidx,late,1.)]+time_terms)
    add(late.size,b'<',(constant+H).ravel(),[(hidx,late,1.),(hidx,period,H)]+time_terms)
    add(late.size,b'<',0.,[(hidx,late,1.),(hidx,period,-H)])
    cost=np.zeros(nvar);constant_obj=0.;ix=np.arange(od,dtype='i4')
    for i in range(nk):
        z=a['rate'][dr[i]];initial=z[:,0];diff=np.diff(z,axis=1);prev=previous[i]
        co=initial*(offset[i,o]+d['dwell'])
        terms=[(ix,cumulative[i],1.),(ix,start[i],-initial),(ix,formation[i],-initial*shift[i,o])]
        for p in range(periods-1):
            terms.append((ix,late[i,o,p],-diff[:,p]))
            cost[late[i,:,p]]=np.bincount(o,weights=diff[:,p],minlength=ns-1)
        add(od,b'<',co,terms)
        cost[cumulative[i]]=-1.
        cost[start[i]]+=initial.sum();cost[formation[i]]+=initial@shift[i,o];constant_obj+=co.sum()
        if prev>=0:
            add(od,b'>',0.,[(ix,cumulative[i],1.),(ix,cumulative[prev],-1.)])
        # Boarding equals the change in cumulative boarded count. Pool
        # capacity is shared across all OD pairs onboard on this segment.
        stops=np.arange(ns-1,dtype='i4')
        relevant=v<ns-1
        terms=[(stops,load[i],1.),(stops[1:],load[i,:-1],-1.),
               (o,cumulative[i],-1.),(v[relevant],cumulative[i,relevant],1.)]
        if prev>=0:
            terms += [(o,cumulative[prev],1.),(v[relevant],cumulative[prev,relevant],-1.)]
        add(ns-1,b'=',0.,terms)
        add(ns-1,b'<',d['unit_capacity'],[(stops,load[i],1.),(stops,formation[i],-d['unit_capacity'])])
    matrix=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nvar)).tocsc()
    del rows,cols,values
    vt=np.full(nvar,b'C');vt[start]=b'I'
    for group in (formation,order,returned,period):
        vt[group]=b'B'
    lb=np.zeros(nvar);lb[start]=1.;ub=np.full(nvar,np.inf);ub[start]=H
    model=csc_model(env,matrix,cost,np.concatenate(signs),np.concatenate(rhs),vt,ub=ub,lb=lb)
    model.ObjCon=float(constant_obj);model.Params.Method=1;model.Params.NodeMethod=1
    def read(raw):
        return dict(start=raw[start],formation=raw[formation],boarded_total=raw[cumulative])
    return model,None,read


def verify(d,a,s):
    start=s['start'];formation=s['formation'];cum=s['boarded_total']
    tol=3e-5
    if (np.any(~np.isfinite(start)) or np.any(~np.isfinite(formation)) or np.any(~np.isfinite(cum))
            or np.max(np.abs(start-np.rint(start)))>tol or np.max(np.abs(formation-np.rint(formation)))>tol
            or start.min()<1.-tol or formation.min()<-tol or formation.max()>1.+tol):
        return dict(passed=False,objective=0.)
    t0=np.rint(start).astype(int);f=np.rint(formation).astype(int)
    dr=a['direction'];o=a['origin'];v=a['dest'];nk=len(dr);ns=a['duration'].shape[1]
    run=a['duration'][dr]+f[:,None]*a['extra'][dr]
    time=t0[:,None]+np.column_stack((np.zeros(nk,dtype=int),np.cumsum(run[:,:-1],axis=1)))
    ok=bool(np.max(time+run)<=d['horizon'])
    resources={}
    for i in range(nk):
        for e in range(ns):
            physical=e if dr[i]==0 else ns-2-e
            key=('shared',physical) if e<ns-1 and physical in a['single'] else (int(dr[i]),e)
            resources.setdefault(key,[]).append((time[i,e],time[i,e]+run[i,e]))
    for intervals in resources.values():
        seq=sorted(intervals)
        ok &= all(end+d['headway']<=nxt for (_,end),(nxt,_) in zip(seq,seq[1:]))
    objective=0.
    for b in (0,1):
        sequence=np.flatnonzero(dr==b);prev_total=np.zeros(len(o));last=None
        for i in sequence:
            if last is not None:
                ok &= bool(np.all(time[i,:-1]>=time[last,:-1]+1))
            earlier=sequence[t0[sequence]<t0[i]]
            inbound=np.flatnonzero(dr!=b)
            ready=time[inbound,-1]+d['decouple']*f[inbound]+d['turnaround']+d['couple']*f[i]
            available=a['initial'][b]-(1+f[earlier]).sum()+(1+f[inbound[ready<=t0[i]]]).sum()
            ok &= len(np.unique(t0[sequence]))==len(sequence) and 1+f[i]<=available
            arrivals_now=arrivals(d,a['rate'][b],time[i,o]+d['dwell'])
            boarded=cum[i]-prev_total
            ok &= bool(np.all(boarded>=-tol) and np.all(cum[i]<=arrivals_now+tol))
            delta=np.bincount(o,weights=boarded,minlength=ns)-np.bincount(v,weights=boarded,minlength=ns)
            loads=np.cumsum(delta)
            ok &= bool(np.all(loads>=-tol) and np.all(loads<=d['unit_capacity']*(1+f[i])+tol))
            objective+=np.sum(arrivals_now-cum[i]);prev_total=cum[i];last=i
    return dict(passed=bool(ok),objective=float(objective))
