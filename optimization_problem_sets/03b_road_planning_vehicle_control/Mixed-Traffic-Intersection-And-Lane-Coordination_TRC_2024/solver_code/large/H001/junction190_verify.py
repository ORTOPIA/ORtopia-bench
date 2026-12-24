"""Replay P0190's physical pairwise headway and signal constraints on the original car order."""
import numpy as np


def replay(d,a,solution):
    x=a['distance'];home=a['home'];h=a['headway'];g,n=x.shape
    lanes=solution['lanes'];when=solution['arrivals'];theta=solution['theta']
    if (lanes.shape!=x.shape or when.shape!=x.shape or theta.shape!=(8,) or
            any(not np.issubdtype(v.dtype,np.integer) for v in (lanes,when,theta)) or
            np.any((lanes!=0)&(lanes!=1)) or np.any(when<x)):
        raise ValueError('Invalid discrete witness or arrival preceding physical travel')
    if not (np.all((theta>=d['min_duration_ticks'])&(theta<=d['max_duration_ticks'])) and
            theta[:2].sum()==theta[4:6].sum() and theta[2:4].sum()==theta[6:].sum()):
        raise ValueError('NEMA timing')
    phase=np.asarray(d['phase_for_lane'],dtype='i4')-1
    start=np.array([sum(theta[i//4*4:i]) for i in range(8)])
    duration=sum(theta[:4]);rows=np.arange(g);approach=rows%4;switched=home!=lanes
    risks=np.zeros_like(home,dtype=bool);possible=np.zeros_like(home,dtype=bool)
    late=np.zeros_like(home,dtype=bool);relaxed=np.zeros_like(x,dtype='i4')
    lower=0;extra=0
    for k in range(n):
        lane=lanes[:,k];p=phase[approach,lane];green=(p==0)|(p==4)
        unsafe=np.any((home!=home[:,k,None]) & (np.abs(x-x[:,k,None])<d['clearance_metres']),axis=1)
        possible[:,k]=a['cav'][:,k] & ~unsafe
        if np.any(switched[:,k] & ~possible[:,k]):raise ValueError('Unsafe lane change')
        # Two changes with the same receiving gap have no original receiving
        # vehicle strictly between them in the ordered platoon.
        intervening=np.zeros(g,bool)
        for j in range(k-1,-1,-1):
            if np.any(switched[:,k] & switched[:,j] & (home[:,j]==home[:,k]) & ~intervening):
                raise ValueError('Two cars claimed the same gap')
            intervening |= home[:,j]!=home[:,k]
        previous=(lanes[:,:k]==lane[:,None])
        if np.any(previous & (when[:,:k]+h[:,None]>when[:,k,None])):raise ValueError('Headway')
        late[:,k]=green & (when[:,k]>theta[p]-d['lost_time_ticks'])
        risks[:,k]=~green | late[:,k]
        queued=(previous & risks[:,:k]).sum(axis=1)*h
        if (np.any(late[:,k] & (when[:,k]<duration+queued)) or
                np.any(~green & ((when[:,k]<start[p]+queued)|(when[:,k]>start[p]+theta[p])))):
            raise ValueError('Phase or queue discharge')
        per_lane=[]
        for dest in (0,1):
            ph=phase[approach,dest]
            bound=np.maximum(x[:,k],(ph%4)*d['min_duration_ticks'])
            for j in range(k):
                must=(~possible[:,j])&(home[:,j]==dest)
                bound=np.where(must,np.maximum(bound,relaxed[:,j]+h),bound)
            per_lane.append(bound)
        for dest in (0,1):
            selected=home[:,k]==dest
            relaxed[selected,k]=per_lane[dest][selected]
        lowest=np.minimum(per_lane[0]+8*(home[:,k]!=0),per_lane[1]+8*(home[:,k]!=1))
        lower+=int((np.where(possible[:,k],lowest,relaxed[:,k])-x[:,k]).sum(dtype='i8'))
    upper=int((when-x).sum(dtype='i8')+8*switched.sum(dtype='i8'))
    if lower>upper:raise ValueError('Physical lower bound exceeds the replayed feasible policy')
    units=8*d['scenarios']
    return dict(passed=True,lower_ticks=lower,upper_ticks=upper,denominator=units,
                lower_bound=lower/units,upper_bound=upper/units,objective=upper/units,
                global_optimum_proved=lower==upper,lane_changes=int(switched.sum()),
                replayed_vehicles=int(x.size),free_lane_decisions=int(possible.sum()),
                lower_source='Per-car minimum over physically safe lanes and all continuous NEMA timings, with mandatory same-lane predecessor headways.',
                upper_source='One common NEMA signal and independently replayed lane and arrival decisions for each traffic forecast.')
