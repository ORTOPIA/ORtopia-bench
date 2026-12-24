"""Flexible shuttle scheduling with onboard riders, dwell, travel and vehicle turnarounds."""
import numpy as np
from scipy import sparse
from core import csc_model




def slots(d,a):
    B,K,P=d['buses'],d['trips'],d['new']
    trip=np.arange(B*K,dtype=np.int32)
    vehicle=trip//K
    fresh=(trip%K>0)|(a['state'][vehicle]==0)
    start=np.where(fresh,0,a['current'][vehicle])
    dwelling=(trip%K==0)&(a['state'][vehicle]==1)
    eligible=(a['org'][None,:P]>=start[:,None])
    eligible&=~(dwelling[:,None]&(a['org'][None,:P]==start[:,None])&(a['want'][None,:]>a['previous'][vehicle,None]))
    t,p=(x.astype(np.int32) for x in np.nonzero(eligible))
    t=np.r_[t,a['old_bus']*K].astype(np.int32)
    p=np.r_[p,P+np.arange(len(a['old_bus']))].astype(np.int32)
    return trip,vehicle,fresh,start,dwelling,t,p


def structure(d,a):
    _,_,_,_,_,t,p=slots(d,a)
    return dict(all_three_live_states=bool(len(np.unique(a['state']))==3),
                onboard_histories=bool(len(a['old_bus'])>0 and (a['historical']<d['current_time']).all()),
                competing_pickup_windows=bool(np.ptp(a['want'])>2 and (a['dest']>a['org']).all()),
                heterogeneous_fleet=bool(np.ptp(a['fare'])>0 and np.ptp(a['fast'])>.01),
                multiple_feasible_assignments=bool(np.min(np.bincount(p)[:d['new']])>1),
                finite_seat_and_dwell_capacity=bool(max(a['size'])<min(a['capacity']) and len(np.unique(a['size']))>1),
                clock_relaxation_is_redundant=bool(d['current_time']+d['departure_window']+d['stops']*d['max_dwell']
                     +d['trips']*np.sum(a['distance'])/min(a['slow'])+d['trips']*d['turnaround']<d['big_m']))


def build(env,d,a):
    B,K,S,P=(d[k] for k in ('buses','trips','stops','new'))
    allp=len(a['org'])
    trips,v,fresh,start,dwelling,t,p=slots(d,a)
    N=B*K;new=p<P
    segment=np.arange(S)[None,:]
    existing=segment>=start[:,None]
    dwell_ok=(segment>=start[:,None]+dwelling[:,None])
    underway=(~fresh)&(~dwelling)
    repeat=trips%K<K-1
    size=0;col={}
    def alloc(name,shape):
        nonlocal size
        num=int(np.prod(shape))
        out=np.arange(size,size+num,dtype=np.int32).reshape(shape);size+=num;col[name]=out
        return out
    alpha=alloc('alpha',N);x=alloc('x',len(t))
    arrival=alloc('arrival',(N,S));depart=alloc('depart',(N,S))
    load=alloc('load',(N,S));board=alloc('board',(N,S));off=alloc('off',(N,S))
    pickup=alloc('pickup',allp);drop=alloc('drop',allp)
    price=np.zeros(size);lb=np.zeros(size);ub=np.full(size,1.e100);types=np.full(size,b'C')
    ub[alpha]=ub[x]=1;types[alpha]=types[x]=b'B'
    # Active trip starts have a fixed window; all remaining empty trips can
    # use minimum travel/dwell times. The structure check proves M exceeds
    # their common horizon, so every omitted inactive clock link holds.
    for clocks in (arrival,depart,pickup,drop):
        ub[clocks]=d['big_m']
    lb[alpha[~fresh]]=1;lb[x[~new]]=1
    lb[pickup[:P]]=a['want'];lb[pickup[P:]]=ub[pickup[P:]]=a['historical'];lb[drop[P:]]=d['current_time']
    ub[load[existing]]=np.broadcast_to(a['capacity'][v,None],(N,S))[existing]
    ub[load[:,-1]]=0
    price[alpha]=a['fare'][v]*d['activation_weight']
    price[pickup]=-d['ride_weight']*a['size']
    price[pickup[:P]]+=d['wait_weight']*a['size'][:P]
    price[drop]=d['ride_weight']*a['size']
    R,C,V=[],[],[];rhs=[];sense=[];row=0
    def rows(shape,sign=b'=',value=0):
        nonlocal row
        num=int(np.prod(shape))
        r=np.arange(row,row+num,dtype=np.int32).reshape(shape);row+=num
        rhs.append(np.broadcast_to(value,r.shape).ravel().astype(float,copy=False));sense.append(np.full(num,sign))
        return r
    def put(rr,cc,z=1.):
        rr,cc,z=np.broadcast_arrays(rr,cc,z)
        R.append(rr.ravel().astype(np.int32,copy=False));C.append(cc.ravel().astype(np.int32,copy=False));V.append(z.ravel().astype(float,copy=False))
    put(rows(allp,value=1)[p],x)
    at=rows(len(t),b'<');put(at,x);put(at,alpha[t],-1)
    at=rows(int(sum(repeat)),b'<');put(at,alpha[repeat],-1);put(at,alpha[trips[repeat]+1])
    at=rows(int(sum(fresh)),b'<');put(at,alpha[fresh])
    keep=fresh[t]
    put(at[np.searchsorted(trips[fresh],t[keep])],x[keep],-1)
    # First-trip activation on the other states is fixed by its variable bound.
    for var,points in ((board,a['org']),(off,a['dest'])):
        at=rows((N,S));put(at,var);put(at[t,points[p]],x,-a['size'][p])
    at=rows(N);put(at,load[:,0]);put(at,board[:,0],-1)
    at=rows((N,S-2));put(at,load[:,1:-1]);put(at,load[:,:-2],-1);put(at,board[:,1:-1],-1);put(at,off[:,1:-1])
    M=d['big_m'];now=d['current_time']
    firstidle=(trips%K==0)&fresh
    lb[arrival[firstidle,0]]=np.maximum(now,a['prev_end'][v[firstidle]]+d['turnaround'])
    for sign,sgn,bound in ((b'>',-M,now-M),(b'<',M,now+d['departure_window']+M)):
        at=rows(int(sum(fresh)),sign,bound);put(at,arrival[fresh,0]);put(at,alpha[fresh],sgn)
    dep_end=depart[repeat,-1]
    at=rows(len(dep_end),b'>',d['turnaround']);put(at,arrival[trips[repeat]+1,0]);put(at,dep_end,-1)
    rt=trips[underway];rs=start[rt]
    lb[arrival[rt,rs]]=now+a['remaining'][v[rt]]/a['fast'][v[rt]]
    ub[arrival[rt,rs]]=now+a['remaining'][v[rt]]/a['slow'][v[rt]]
    dt=trips[dwelling];ds=start[dt];past=a['previous'][v[dt]]
    lb[arrival[dt,ds]]=ub[arrival[dt,ds]]=past
    lb[depart[dt,ds]]=now;ub[depart[dt,ds]]=past+d['max_dwell']
    for counts,duration in ((board,d['board_time']),(off,d['alight_time'])):
        at=rows(len(dt),b'>',past);put(at,depart[dt,ds]);put(at,counts[dt,ds],-duration)
    count=int(dwell_ok.sum());D=depart[dwell_ok];A=arrival[dwell_ok]
    # Onboard riders boarded before the active portion of their trip, so
    # board equals new boarding throughout the modeled regular dwell intervals.
    for counts,duration in ((board,d['board_time']),(off,d['alight_time'])):
        at=rows(count,b'>');put(at,D);put(at,A,-1);put(at,counts[dwell_ok],-duration)
    at=rows(count,b'<');put(at,D);put(at,A,-1);put(at,board[dwell_ok],-M);put(at,off[dwell_ok],-M)
    at=rows(count,b'<',d['max_dwell']);put(at,D);put(at,A,-1)
    use=existing[:,:-1]
    for sign,speed in ((b'>',a['fast']),(b'<',a['slow'])):
        gap=(a['distance']/speed[v,None])[use]
        at=rows(len(gap),sign,gap);put(at,arrival[:,1:][use]);put(at,depart[:,:-1][use],-1)
    for mask,clocks,point in ((new,pickup,a['org']),(np.ones(len(t),dtype=bool),drop,a['dest'])):
        col_a=arrival[t[mask],point[p[mask]]]
        for sign in (1,-1):
            at=rows(len(col_a),b'<',M);put(at,clocks[p[mask]],sign);put(at,col_a,-sign);put(at,x[mask],M)
    matrix=sparse.coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(row,size))
    R.clear();C.clear();V.clear()
    model=csc_model(env,matrix,price,np.concatenate(sense),np.concatenate(rhs),types,ub,lb=lb)
    model.ObjCon=-d['wait_weight']*float(a['size'][:P]@a['want'])
    def reader(val):
        assigned=val[x]>.5
        err=max(float(abs(val[z]-np.rint(val[z])).max(initial=0.)) for z in (alpha,x))
        return dict(trip=t[assigned],group=p[assigned],active=val[alpha],arrive=val[arrival],depart=val[depart],
                    pickup=val[pickup],drop=val[drop],binary_error=np.array([err]))
    return model,None,reader


def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    B,K,S,P=(d[key] for key in ('buses','trips','stops','new'))
    N=B*K;allp=len(a['org'])
    trip,group,active,A,D,pick,drop=(s[k] for k in ('trip','group','active','arrive','depart','pickup','drop'))
    if (tuple(z.shape for z in (trip,group,active,A,D,pick,drop))!=((allp,),(allp,),(N,),(N,S),(N,S),(allp,),(allp,))
            or not np.issubdtype(group.dtype,np.integer) or not np.issubdtype(trip.dtype,np.integer)
            or not np.array_equal(np.sort(group),np.arange(allp)) or np.any((trip<0)|(trip>=N))
            or any(not np.isfinite(val).all() for val in s.values())):
        return dict(passed=False,objective=0.)
    peak=float(max(s['binary_error']))
    def le(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    def eq(v):le(abs(v))
    for z in (active,A,D,pick,drop):le(-z)
    for z in (A,D,pick,drop):le(z-d['big_m'])
    le(active-1);eq(active-np.rint(active));le(1-active[trip])
    mapping=np.empty(allp,dtype=int);mapping[group]=trip
    eq(mapping[P:]-a['old_bus']*K);eq(pick[P:]-a['historical'])
    now=d['current_time'];M=d['big_m']
    le(now-drop[P:]);le(a['want']-pick[:P])
    le(np.diff(active.reshape(B,K),axis=1))
    for t in range(N):
        b,k=divmod(t,K);state=a['state'][b];fresh=bool(k or state==0);start=0 if fresh else a['current'][b]
        dwell_start=start+int(not fresh and state==1)
        ix=np.flatnonzero(mapping==t);new=ix[ix<P]
        if fresh:
            le(active[t]-len(ix));le(now-M*(1-active[t])-A[t,0]);le(A[t,0]-now-d['departure_window']-M*(1-active[t]))
        else:
            eq(active[t]-1);le(start-a['org'][new])
        if not k and state==0:le(max(now,a['prev_end'][b]+d['turnaround'])-A[t,0])
        if k:le(D[t-1,-1]+d['turnaround']-A[t,0])
        on=np.bincount(a['org'][ix],weights=a['size'][ix],minlength=S)
        out=np.bincount(a['dest'][ix],weights=a['size'][ix],minlength=S)
        newon=np.bincount(a['org'][new],weights=a['size'][new],minlength=S)
        load=np.cumsum(on-out)
        le(load[start:]-a['capacity'][b]);le(-load);eq(load[-1])
        if not k and state==2:
            travel=A[t,start]-now;le(a['remaining'][b]/a['fast'][b]-travel);le(travel-a['remaining'][b]/a['slow'][b])
        if not k and state==1:
            prev=a['previous'][b];eq(A[t,start]-prev);le(now-D[t,start])
            le(prev+max(d['board_time']*on[start],d['alight_time']*out[start])-D[t,start]);le(D[t,start]-prev-d['max_dwell'])
        dwell=D[t,dwell_start:]-A[t,dwell_start:]
        le(d['board_time']*newon[dwell_start:]-dwell);le(d['alight_time']*out[dwell_start:]-dwell)
        le(dwell-d['max_dwell']);le(dwell-M*(newon+out)[dwell_start:])
        gaps=A[t,start+1:]-D[t,start:-1]
        le(a['distance'][start:]/a['fast'][b]-gaps);le(gaps-a['distance'][start:]/a['slow'][b])
        eq(pick[new]-A[t,a['org'][new]]);eq(drop[ix]-A[t,a['dest'][ix]])
    value=float(d['wait_weight']*a['size'][:P]@(pick[:P]-a['want'])+d['ride_weight']*a['size']@(drop-pick)+
                d['activation_weight']*np.repeat(a['fare'],K)@active)
    return dict(passed=bool(peak<=1e-5),max_violation=peak,objective=value)
