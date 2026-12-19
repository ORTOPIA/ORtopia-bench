"""Evaluate a frozen occupancy-indexed dispatch table under the continuous-time population law."""
import hashlib
import importlib.util
import os
import math
from pathlib import Path

import numpy as np
from numba import njit


def _source_engine():
    parent = Path(__file__).resolve().parent.parent
    source_dir = os.environ.get("IV04_SOURCE_DIR")
    paths = ([Path(source_dir) / "solver.py"] if source_dir else []) + [
        parent / "solver.py", parent / "original_population/solver.py", parent / "iv04_original_model/solver.py"]
    for path in paths:
        if path.is_file():
            spec = importlib.util.spec_from_file_location("iv04_original_event_engine", path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
    raise FileNotFoundError("Missing adjacent IV-04 original_population/solver.py")


source = _source_engine()


@njit
def row_index(z, thresholds, radices):
    row = 0
    for i in range(len(z)):
        left, right = 0, radices[i]
        if z[i] < thresholds[i, 0]:
            return -1
        while right-left > 1:
            mid=(left+right)//2
            if z[i] >= thresholds[i,mid]:
                left=mid
            else:
                right=mid
        row=row*radices[i]+left
    return row


@njit
def dispatch(z, staff, order, cls, pool, mu, table, key, action, queue, free, service,
             greedy_queue, greedy_free, track_difference):
    queue[:] = z
    free[:] = staff
    action[:] = 0
    service[:] = 0
    positive = False
    if key >= 0:
        for j in range(len(cls)):
            i,k=cls[j],pool[j]
            target=table[key,j]
            cap=min(queue[i],free[k])
            if target < -1e-11 or target > cap+1e-8*(1+staff[k]+z[i]):
                raise ValueError("Tabulated reservation violates the actual availability or staffing constraint")
            reserve=min(cap,max(0.0,target))
            action[j]=reserve
            queue[i]-=reserve
            free[k]-=reserve
            if reserve>0:
                positive=True
    for j in order:
        i,k=cls[j],pool[j]
        extra=min(queue[i],free[k])
        action[j]+=extra
        queue[i]-=extra
        free[k]-=extra
    for j in order:
        service[cls[j]]+=mu[j]*action[j]
    changed=False
    if key>=0 and positive and track_difference:
        greedy_queue[:]=z
        greedy_free[:]=staff
        for j in order:
            i,k=cls[j],pool[j]
            baseline=min(greedy_queue[i],greedy_free[k])
            greedy_queue[i]-=baseline
            greedy_free[k]-=baseline
            if abs(action[j]-baseline)>1e-9:
                changed=True
    return positive,changed


@njit
def sample_path(knots,rates,cumulative,cls,pool,mu,gamma,penalty,price,staff,order,
                thresholds,radices,table,seed,enabled,capture,visits,metrics):
    np.random.seed(seed)
    atom=np.searchsorted(cumulative,np.random.random()*cumulative[-1],side="right")
    m=len(gamma)
    z=np.zeros(m,dtype=np.int64)
    queue=np.empty(m); free=np.empty(len(staff)); service=np.empty(m)
    greedy_queue=np.empty(m); greedy_free=np.empty(len(staff))
    action=np.empty(len(cls))
    arrival=np.empty(m); slope=np.empty(m)
    events=[]
    active_rows=[]
    paid=0.0; compensated=0.0; active_time=0.0
    for h in range(len(knots)-1):
        start,end=knots[h],knots[h+1]
        t=start
        slope_sum=0.
        for i in range(m):
            slope[i]=(rates[atom,h+1,i]-rates[atom,h,i])/(end-start)
            slope_sum+=slope[i]
        while t<end:
            key=row_index(z,thresholds,radices) if enabled else -1
            positive,changed=dispatch(z,staff,order,cls,pool,mu,table,key,action,queue,free,
                                      service,greedy_queue,greedy_free,enabled)
            if enabled:
                if key>=0:
                    visits[key]+=1
                    metrics[0]+=1
                    metrics[2]+=int(positive)
                    metrics[3]+=int(changed)
                else:
                    metrics[1]+=1
            current=0.;cost_rate=0.
            for i in range(m):
                arrival[i]=rates[atom,h,i]+slope[i]*(t-start)
                current+=arrival[i]+service[i]+gamma[i]*queue[i]
                cost_rate+=penalty[i]*gamma[i]*queue[i]
            span=end-t
            integrated=span*(current+.5*slope_sum*span)
            exponential=-math.log1p(-np.random.random())
            if exponential>=integrated or integrated<=0:
                compensated+=cost_rate*span
                if key>=0:
                    active_time+=span
                break
            denominator=current+math.sqrt(max(0.,current*current+2*slope_sum*exponential))
            dt=2*exponential/denominator if denominator else 0.
            t+=dt
            compensated+=cost_rate*dt
            if key>=0:
                active_time+=dt
            choice=np.random.random()*(current+slope_sum*dt)
            selected=-1;positive_channel=-1
            for c in range(3*m):
                i=c%m
                if c<m:
                    intensity=max(0.,arrival[i]+slope[i]*dt)
                elif c<2*m:
                    intensity=service[i]
                else:
                    intensity=gamma[i]*queue[i]
                if intensity>0:
                    positive_channel=c
                choice-=intensity
                if choice<0:
                    selected=c
                    break
            if selected<0:
                selected=positive_channel
            if selected<0:
                raise ArithmeticError("No positive event hazard")
            kind,i=selected//m,selected%m
            if kind==0:
                z[i]+=1
            else:
                if z[i]<=0:
                    raise ArithmeticError("Departed an empty class")
                z[i]-=1
                if kind==2:
                    paid+=penalty[i]
            if capture:
                events.append((t,kind,i))
                active_rows.append(key)
    return paid,compensated,atom,events,active_rows,active_time


def _arrays(table, data, priority, enabled):
    m=len(data[6]);r=len(data[8]);ell=len(data[3])
    staff=np.ascontiguousarray(table["staffing"],dtype=float)
    order=np.ascontiguousarray(priority,dtype=np.int64)
    if staff.shape!=(r,) or not np.isfinite(staff).all() or np.any(staff<0):
        raise ValueError("Invalid staffing")
    if order.ndim!=1 or sorted(order.tolist())!=list(range(ell)):
        raise ValueError("Invalid activity permutation")
    if not enabled:
        return staff,order,np.ones((m,1),dtype=np.int64),np.ones(m,dtype=np.int64),np.empty((1,ell))
    thresholds=np.ascontiguousarray(table["thresholds"],dtype=np.int64)
    radices=np.ascontiguousarray(table["radices"],dtype=np.int64)
    allocations=np.ascontiguousarray(table["allocations"],dtype=float)
    if (radices.shape!=(m,) or np.min(radices)<1 or thresholds.ndim!=2 or
            thresholds.shape[0]!=m or thresholds.shape[1]<radices.max() or
            allocations.shape!=(math.prod(map(int,radices)),ell) or not np.isfinite(allocations).all()):
        raise ValueError("Invalid policy table dimensions or values")
    for i,n in enumerate(radices):
        if thresholds[i,0]<0 or np.any(np.diff(thresholds[i,:n])<=0):
            raise ValueError("Invalid occupancy intervals")
    fraction = float(table.get("reserve_fraction",1.0))
    if not 0 < fraction <= 1:
        raise ValueError("Reservation fraction must be positive and at most one")
    if fraction != 1.0:
        allocations = allocations * fraction
    return staff,order,thresholds,radices,allocations


def _panel(instance,table,priority,paths,stage,enabled,capture):
    if paths<2 or not stage.startswith("explicit-"):
        raise ValueError("Use at least two paths and a disjoint explicit-* seed namespace")
    data=source.prepare(instance)
    staff,order,thresholds,radices,allocations=_arrays(table,data,priority,enabled)
    seeds=source.seed_sequence(instance,stage,int(paths))
    if len(set(seeds))!=len(seeds):
        raise ValueError("Repeated trajectory seed")
    visits=np.zeros(len(allocations),dtype=np.int64)
    metrics=np.zeros(4,dtype=np.int64)
    losses=[];areas=[];atoms=[];trace=None;active_time=0.
    for j,seed in enumerate(seeds):
        save=capture and j==0
        loss,area,a,events,keys,duration=sample_path(*data,staff,order,thresholds,radices,allocations,seed,
                                                     enabled,save,visits,metrics)
        losses.append(loss);areas.append(area);atoms.append(a);active_time+=duration
        if save:
            trace=dict(seed=seed,atom_index=a,events=[[t,int(kind),int(i)] for t,kind,i in events],
                       row_before_event=[int(k) for k in keys])
    stats=source.statistics(data,staff,seeds,losses,areas,atoms)
    ids=np.flatnonzero(visits).astype("<i8")
    usage=dict(table_lookups=int(metrics[0]),fallback_lookups=int(metrics[1]),distinct_rows=len(ids),
               nonzero_table_lookups=int(metrics[2]),different_from_priority_lookups=int(metrics[3]),
               table_time_fraction=active_time/(paths*data[0][-1]),
               distinct_rows_digest=hashlib.sha256(ids.tobytes()).hexdigest(),
               total_decision_intervals=int(metrics[0]+metrics[1]))
    return dict(evaluation=stats,trace=trace,visits=usage,stage=stage)


def evaluate(instance,table,priority,*,paths=384,stage="explicit-heldout",capture=True):
    """Evaluate exactly this table on fresh source paths. Allocations are base reservations."""
    return _panel(instance,table,priority,paths,stage,True,capture)


def compare(instance,table,priority,prior_staffing,prior_priority,*,paths=384,stage="explicit-heldout"):
    """Paired out-of-sample evaluation of a frozen fitted table and the archived priority policy."""
    candidate=evaluate(instance,table,priority,paths=paths,stage=stage)
    baseline=_panel(instance,{"staffing":prior_staffing},prior_priority,paths,stage,False,False)
    former=baseline["evaluation"];current=candidate["evaluation"]
    diffs=(np.asarray(current["abandonment_costs"])-np.asarray(former["abandonment_costs"]) +
           (current["personnel_cost"]-former["personnel_cost"]))
    return dict(table=candidate,baseline=dict(evaluation=former,staffing=list(prior_staffing),priority=list(prior_priority)),
                paired_mean_difference=float(diffs.mean()),paired_standard_error=float(diffs.std(ddof=1)/math.sqrt(paths)))

