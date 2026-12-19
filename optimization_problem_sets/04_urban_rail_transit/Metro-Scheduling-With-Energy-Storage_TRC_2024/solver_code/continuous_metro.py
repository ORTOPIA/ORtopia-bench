"""Continuous metro service, with one operating timetable and persistent platform storage."""
import math
import time
import numpy as np


def stored_traction(braking,used,traction,incoming,initial,capacity,charge,discharge,rho):
    total=0.
    for s in range(braking.shape[0]):
        state=initial
        for j in range(braking.shape[1]):
            gain=min(charge*max(0.,braking[s,j]-used[s,j]/rho),capacity-state);state+=gain
            take=min(discharge*state,max(0.,traction[s,j]-incoming[s,j]));state-=take/discharge
            total+=take
    return total


def arrays(data):
    names=('run_plan','dwell_plan','departure_plan','run_disturbance','dwell_disturbance','initial_arrivals','previous_departures','arrival_rates','alighting_rates')
    a={k:np.asarray(data[k],dtype=float) for k in names};s,j=a['dwell_plan'].shape
    if s!=10 or j!=data['operating_trains']:raise ValueError('Invalid metro timetable dimensions')
    for k in names:
        shape=(s-1,j) if k.startswith('run_') else (s,) if k=='previous_departures' else (j,) if k=='initial_arrivals' else (s,j)
        if a[k].shape!=shape or not np.isfinite(a[k]).all():raise ValueError('Incorrect/nonfinite field '+k)
    try:
        from numba import njit
        compiled=njit(stored_traction)
    except ImportError:compiled=stored_traction
    a['storage_evaluator']=compiled
    return a


def score(data,a,xx,gg,custom=None,keep=False):
    if xx.shape!=a['run_plan'].shape or gg.shape!=a['dwell_plan'].shape or not np.isfinite(xx).all() or not np.isfinite(gg).all():raise ValueError('Invalid train-control dimensions')
    if np.max(abs(xx))>30 or np.max(abs(gg))>15:raise ValueError('Train control exceeds source bounds')
    r=a['run_plan']+a['run_disturbance']+xx;l=a['dwell_plan']+a['dwell_disturbance']+gg;S,J=l.shape
    arr=np.empty_like(l);dep=np.empty_like(l);arr[0]=a['initial_arrivals'];dep[0]=arr[0]+l[0]
    for s in range(1,S):arr[s]=dep[s-1]+r[s-1];dep[s]=arr[s]+l[s]
    h=np.column_stack((dep[:,0]-a['previous_departures'],np.diff(dep,axis=1)))
    if h[:,1:].min()<data['min_headway']-1e-8 or h.min()<0 or l.min()<data['min_dwell']-1e-8 or r[4].min()<300 or r[4].max()>600:raise ValueError('Headway, dwell or turnaround violation')
    cap=data['capacity'];n=np.zeros_like(dep);awaiting=0.;dwell_slack=math.inf;passenger_bound=0.
    for s in range(S):
        prev=n[s-1] if s else np.zeros(J);off=a['alighting_rates'][s]*prev;arrivals=a['arrival_rates'][s]*h[s];room=cap-prev+off
        if np.all(arrivals<=room):
            board=arrivals;backlog=np.zeros(J)
        else:
            cum=np.cumsum(arrivals-room);backlog=cum-np.minimum(0,np.minimum.accumulate(cum))
            board=arrivals+np.r_[0.,backlog[:-1]]-backlog
        n[s]=prev+board-off
        awaiting+=np.sum(np.r_[0.,backlog[:-1]]*h[s])
        dwell_slack=min(dwell_slack,float(np.min(l[s]-data['door_seconds']-data['boarding_seconds_per_passenger']*(board+off))))
        passenger_bound=max(passenger_bound,float(n[s].max()))
    if dwell_slack< -1e-8:raise ValueError('Boarding and alighting exceed available dwell time')
    tra=np.zeros_like(l);brk=np.zeros_like(l);acc=np.zeros_like(l);dec=np.zeros_like(l)
    for s,levels in enumerate(data['running_levels']):
        ix=np.searchsorted(levels['lower_time'],r[s],side='right')-1
        if ix.min()<0:raise ValueError('A run time falls below every energy level')
        mass=data['empty_mass_tonnes']+data['passenger_mass_tonnes']*n[s]
        tra[s]=mass*np.asarray(levels['traction_kwh_per_tonne'])[ix];brk[s+1]=mass*np.asarray(levels['braking_kwh_per_tonne'])[ix]
        acc[s]=np.asarray(levels['acceleration_seconds'])[ix];dec[s+1]=np.asarray(levels['deceleration_seconds'])[ix]
    out=np.zeros_like(l);received=np.zeros_like(l);saved=[];sparse_seen=set();pair_count=0
    for s in range(S):
        opposite=S-1-s
        if np.any(np.diff(dep[opposite])<=acc[opposite].max()+dec[s].max()) or np.any(np.diff(arr[s])<=acc[opposite].max()+dec[s].max()):
            raise ValueError('Source service spacing does not separate current braking and acceleration intervals')
        if custom is None:
            k=np.searchsorted(dep[opposite],arr[s],side='left')-1;good=k>=0;j=np.flatnonzero(good);indices=k[good]
            overlap=np.maximum(0.,np.minimum(arr[s,j],dep[opposite,indices]+acc[opposite,indices])-np.maximum(arr[s,j]-dec[s,j],dep[opposite,indices]))
            valid=overlap>1e-8;j=j[valid];indices=indices[valid];overlap=overlap[valid];pair_count+=len(j)
            z=np.minimum.reduce((data['rho1']*brk[s,j],data['rho2_kwh_per_second']*overlap,tra[opposite,indices]))
            out[s,j]=z;received[opposite,indices]=z
            if keep:saved.extend([s,int(a0),int(b0),float(val)] for a0,b0,val in zip(j,indices,z) if val)
    if custom is not None:
        for row in custom:
            if len(row)!=4:raise ValueError('Invalid energy transfer coordinate')
            s,j,k,z=row
            if any(type(v) not in (int,float) or not math.isfinite(v) or int(v)!=v for v in (s,j,k)):raise ValueError('Nonintegral energy transfer coordinate')
            s,j,k=map(int,(s,j,k));key=s,j,k
            if not 0<=s<S or not 0<=j<J or not 0<=k<J or key in sparse_seen:raise ValueError('Repeated/out-of-range energy transfer coordinate')
            sparse_seen.add(key);z=float(z);op=S-1-s;duration=max(0.,min(arr[s,j],dep[op,k]+acc[op,k])-max(arr[s,j]-dec[s,j],dep[op,k]))
            if not math.isfinite(z) or z<0 or z>data['rho2_kwh_per_second']*duration+1e-8:raise ValueError('Transfer exceeds physical overlap')
            out[s,j]+=z;received[op,k]+=z
        if np.max(out-data['rho1']*brk)>1e-8 or np.max(received-tra)>1e-8:raise ValueError('Transfer exceeds available braking energy or traction demand')
        pair_count=len(sparse_seen)
    use=a['storage_evaluator'](brk,out,tra,received,data['initial_storage_kwh'],data['storage_capacity_kwh'],data['charge_efficiency'],data['discharge_efficiency'],data['rho1'])
    aux=np.sum((data['auxiliary_kw']+data['passenger_auxiliary_kw']*n[:-1])*(arr[1:]-arr[:-1])/3600.)
    w=data['weights'];F1=w[0]*np.sum((dep-a['departure_plan'])**2)+w[1]*np.sum((h[:,1:]-data['planned_headway'])**2)
    F2=w[2]*.5*np.sum(a['arrival_rates']*h*h)+w[3]*awaiting;F3=w[4]*(np.sum(tra)+aux-np.sum(received)-use);F4=w[5]*(np.sum(xx*xx)+np.sum(gg*gg))
    return float(F1+F2+F3+F4),saved,{'minimum_passenger_dwell_slack':dwell_slack,'largest_onboard':passenger_bound,'positive_overlap_entries':pair_count,
                                    'components':[float(x) for x in (F1,F2,F3,F4)]}


def controllable(data,a=None):
    a=arrays(data) if a is None else a;J=a['dwell_plan'].shape[1];epsilon=.01
    headways=np.diff(a['departure_plan'],axis=1)
    free=np.r_[np.all(headways>=data['min_headway']+epsilon,axis=0),True]
    # At the compensated schedule, changing any one train/station control by
    # epsilon delays only that train at that station and downstream. Upper-bound
    # boardings plus alightings using all stations since the previous terminus.
    h=np.column_stack((a['departure_plan'][:,0]-a['previous_departures'],headways));load=np.zeros(J);peak=0.
    for st in range(10):
        off=a['alighting_rates'][st]*load;board=a['arrival_rates'][st]*(h[st]+epsilon)
        load=load-off+board
        if np.max(load)>data['capacity'] or np.any(a['dwell_plan'][st]<data['door_seconds']+data['boarding_seconds_per_passenger']*(off+board)):raise ValueError('Independent perturbation needs a tighter passenger bound')
    if a['run_plan'][4].max()+epsilon>600 or np.max(abs(a['run_disturbance']))+epsilon>=30 or np.max(abs(a['dwell_disturbance']))+epsilon>=15:raise ValueError('No feasible one-sided control perturbation')
    return int(free.sum())*19


def check(data,result,a=None):
    try:
        a=arrays(data) if a is None else a;p=result['decision_values']
        if p['encoding']!='continuous_metro_controls_v1':raise ValueError('Unrecognized train-control encoding')
        val,_,stats=score(data,a,np.asarray(p['run_adjustment'],dtype=float),np.asarray(p['dwell_adjustment'],dtype=float),custom=p['immediate_transfers'])
        if 'objective_value' in result:
            obj=float(result['objective_value'])
            if not math.isfinite(obj) or abs(obj-val)>1e-5+1e-10*abs(val):raise ValueError('Wrong metro objective')
        return dict(passed=True,objective_recomputed=val,source_pair_rows_checked=10*data['operating_trains']**2,**stats)
    except (TypeError,ValueError,KeyError,IndexError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


def solve(data,budget):
    started=time.monotonic();a=arrays(data);x=-a['run_disturbance'].copy();g=-a['dwell_disturbance'].copy();best=score(data,a,x,g)[0];calls=1
    for sweep in range(2):
        for step in (10.,5.,2.,1.):
            for source,dist,bound in ((x,a['run_disturbance'],30),(g,a['dwell_disturbance'],15)):
                changed=np.flatnonzero(dist);offset=(7*sweep+int(step))%source.size
                dispersed=(np.linspace(0,source.size-1,8,dtype=int)+offset)%source.size
                sample=sorted(set(changed[(int(step)+sweep)%3::3]).union(dispersed))
                for coordinate in sample:
                    idx=np.unravel_index(coordinate,source.shape)
                    for sign in (-1.,1.):
                        old=source[idx];new=old+sign*step
                        if abs(new)>bound:continue
                        source[idx]=new
                        try:trial=score(data,a,x,g)[0]
                        except ValueError:trial=math.inf
                        calls+=1
                        if trial<best-1e-9:best=trial
                        else:source[idx]=old
                    if time.monotonic()-started>budget-10:break
                if time.monotonic()-started>budget-10:break
            if time.monotonic()-started>budget-10:break
        if time.monotonic()-started>budget-10:break
    value,flow,details=score(data,a,x,g,keep=True)
    dec=dict(encoding='continuous_metro_controls_v1',run_adjustment=x.tolist(),dwell_adjustment=g.tolist(),immediate_transfers=flow)
    replay=check(data,dict(decision_values=dec,objective_value=value),a)
    if not replay['passed']:raise ValueError(replay)
    return dict(status='feasible_heuristic',objective_value=value,decision_values=dec,validation=replay,evaluations=calls,runtime_seconds=time.monotonic()-started,
                independent_controls=controllable(data,a),method='Original two bounded coordinate sweeps over perturbed and dispersed controls with full passenger, train, overlap and storage dynamics.')
