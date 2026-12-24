"""Common NEMA signal timing and scenario-specific lane and arrival decisions for P0190."""
import numpy as np

TICK=8
PHASES=np.array([[0,1],[4,5],[2,3],[6,7]])
MAX_THETA=288
MIN_THETA=80




def geometry(d,a):
    dist=a['distance'];home=a['home'];rows,n=dist.shape
    movable=a['cav'].copy();labels=np.empty_like(home,dtype='i2')
    # A gap is identified by receiving lane and number of receiving cars ahead.
    for origin in (0,1):
        target=home!=origin
        front=np.maximum.accumulate(np.where(target,dist,-30000),axis=1)
        rear=np.minimum.accumulate(np.where(target,dist,30000)[:,::-1],axis=1)[:,::-1]
        select=~target
        safe=(dist.astype('i4')-front>=d['clearance_metres']) & (rear.astype('i4')-dist>=d['clearance_metres'])
        movable[select]&=safe[select]
        gaps=origin*(n+1)+np.cumsum(target,axis=1)
        labels[select]=gaps[select]
    return movable,labels


def dimensions(d,a,move):
    # Count primary lane-assignment choices only when both actions are physically possible.
    # Count headway implications even after removing actions ruled out by the source data.
    dist=a['distance'];home=a['home'];n=dist.shape[1];rows=int(dist.size)
    head=0
    for lane in (0,1):
        available=move | (home==lane)
        c=available.sum(axis=1,dtype='i8')
        head+=int((c*(c-1)//2).sum())
    # Every physically possible destination has an original signal constraint tying
    # its continuous arrival to shared phase durations (27) or (31). Count one
    # such row per possible lane. All pairwise headways are excluded from the cutoff.
    windows=rows+int(move.sum())
    return dict(variables=windows+8,constraints=windows,
                primary_arrivals=rows,free_lane_decisions=int(move.sum()),shared_signal_durations=8,
                distinct_arrival_signal_conditions=windows,additional_pairwise_headway_conditions=head,
                full_counts_are_lower_bounds=True)


def signal(theta):
    t=np.asarray(theta)
    if t.shape!=(8,) or not np.isfinite(t).all() or np.any(t<MIN_THETA) or np.any(t>MAX_THETA):
        raise ValueError('Phase duration bounds')
    if (abs(t[:2].sum()-t[4:6].sum())>1e-9 or abs(t[2:4].sum()-t[6:].sum())>1e-9):
        raise ValueError('NEMA barrier timing')
    starts=np.r_[0,np.cumsum(t[:3]),0,np.cumsum(t[4:7])]
    return starts,t[:4].sum()


def evaluate(d,a,geometry_data,theta,lanes,groups=None,return_arrivals=False):
    """Earliest physically admissible arrivals, or an infeasibility flag, for each approach."""
    times=a['distance'];home=a['home'];dh=a['headway'];allowed,gap=geometry_data
    if groups is None:groups=np.arange(len(home))
    else:times,home,dh,allowed,gap=(v[groups] for v in (times,home,dh,allowed,gap))
    if lanes.shape!=home.shape or not np.all((lanes==0)|(lanes==1)):raise ValueError('Lane array')
    starts,cycle=signal(theta)
    g,n=home.shape;idx=np.arange(g);pair=PHASES[groups%4]
    avail=np.zeros((g,2),dtype=np.result_type(times,theta,'i4'))
    count=np.zeros((g,2),'i2');used=np.zeros((g,2*(n+1)),bool)
    valid=np.ones(g,bool);cost=np.zeros(g,dtype=avail.dtype)
    all_t=np.empty((g,n),dtype=avail.dtype) if return_arrivals else None
    for k in range(n):
        lane=lanes[:,k];p=pair[idx,lane];isgreen=p%4==0
        free=times[:,k];changed=lane!=home[:,k];k_gap=gap[:,k]
        valid&=~changed | (allowed[:,k] & ~used[idx,k_gap])
        used[idx,k_gap]|=changed
        queue=count[idx,lane].astype('i4')*dh
        earliest=np.maximum(free,avail[idx,lane]);late=isgreen & (earliest>theta[p]-d['lost_time_ticks'])
        arrival=np.maximum(earliest,np.where(isgreen,np.where(late,cycle+queue,0),starts[p]+queue))
        valid&=isgreen | (arrival<=starts[p]+theta[p])
        avail[idx,lane]=arrival+dh
        count[idx,lane]+=~isgreen | late
        if return_arrivals:all_t[:,k]=arrival
        cost+=arrival-free+TICK*changed
    return cost,valid,all_t


def lower_bound(d,a,move):
    """Physical lower bound for every timing and every feasible lane assignment."""
    home=a['home'];free=a['distance'];dh=a['headway'];g,n=home.shape
    phases=PHASES[np.arange(g)%4]
    red_start=phases%4*MIN_THETA
    ready=np.zeros((g,2),'i4');total=0
    for k in range(n):
        fixed=~move[:,k];current=free[:,k]
        earliest=np.maximum(np.maximum(red_start,ready),current[:,None])
        cost=earliest-current[:,None]+TICK*(np.arange(2)!=home[:,k,None])
        total+=int(np.where(fixed,cost[np.arange(g),home[:,k]],cost.min(axis=1)).sum(dtype='i8'))
        for lane in (0,1):
            must=fixed & (home[:,k]==lane)
            ready[must,lane]=earliest[must,lane]+dh[must]
    return total
