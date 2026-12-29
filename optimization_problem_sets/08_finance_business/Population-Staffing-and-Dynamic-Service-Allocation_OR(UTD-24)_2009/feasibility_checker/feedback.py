"""Evaluate a staffing and state feedback rule on independent population paths."""
from itertools import product
from math import isfinite, prod, log1p, sqrt
import numpy as np
from numba import njit
from table_events import row_index, source


class Infeasible(ValueError):
    pass


def check_table(params, staff, policy):
    """Prove feasibility for every occupancy in every cell, including unseen cells."""
    m,ell = params["m"],params["ell"]
    if set(policy) != {"staffing","rule","priority","thresholds","allocations","fill_residual"}:
        raise ValueError("An occupancy table needs thresholds, allocations and fill_residual")
    if type(policy["fill_residual"]) is not bool:
        raise ValueError("fill_residual must be Boolean")
    cuts = policy["thresholds"]
    if not isinstance(cuts,list) or len(cuts)!=m:
        raise ValueError("One threshold list per class required")
    for row in cuts:
        if (not isinstance(row,list) or not row or row[0]!=0 or
                any(type(v) is not int or not 0<=v<2**63 for v in row) or
                any(a>=b for a,b in zip(row,row[1:]))):
            raise ValueError("Expected increasing integer thresholds starting at zero")
    counts = np.array(list(map(len,cuts)), dtype=np.int64)
    table = policy["allocations"]
    if not isinstance(table,list) or len(table)!=prod(map(int,counts)):
        raise ValueError("Missing or extra state rows")
    for low, action in zip(product(*cuts),table):
        if (not isinstance(action,list) or len(action)!=ell or
                any(type(x) not in (int,float) or not isfinite(x) for x in action)):
            raise ValueError("One finite reservation per activity required")
        free,q = list(staff),list(low)
        for x,i,j in zip(action,params["activity_class"],params["activity_pool"]):
            if x<0 or x>min(q[i-1],free[j-1])+1e-10:
                raise Infeasible("Reservation violates a class or pool constraint at a cell minimum")
            q[i-1]-=x
            free[j-1]-=x
    thresholds = np.zeros((m, max(counts)),dtype=np.int64)
    for i,row in enumerate(cuts):
        thresholds[i,:len(row)] = row
    return thresholds,counts,np.asarray(table,dtype=float),policy["fill_residual"]


@njit
def path(knots,rates,cumulative,cls,pool,mu,gamma,penalty,price,staff,order,
         thresholds,counts,table,fill,seed):
    np.random.seed(seed)
    atom=np.searchsorted(cumulative,np.random.random()*cumulative[-1],side="right")
    m=len(gamma)
    z=np.zeros(m,dtype=np.int64)
    paid=area=0.
    for h in range(len(knots)-1):
        start,end=knots[h],knots[h+1]
        slope=(rates[atom,h+1]-rates[atom,h])/(end-start)
        t=start
        while t<end:
            key=row_index(z,thresholds,counts)
            q=z.astype(np.float64)
            free=staff.copy()
            service=np.zeros(m)
            for j in range(len(cls)):
                i,r=cls[j],pool[j]
                units=min(table[key,j],q[i],free[r])
                free[r]-=units
                q[i]-=units
                service[i]+=mu[j]*units
            if fill:
                for j in order:
                    i,r=cls[j],pool[j]
                    units=min(q[i],free[r])
                    q[i]-=units
                    free[r]-=units
                    service[i]+=mu[j]*units
            # The atom is hidden from dispatch. It only drives arrival intensities.
            arrivals=rates[atom,h]+slope*(t-start)
            abandon=gamma*q
            rate=(arrivals+service+abandon).sum()
            span=end-t
            drift=slope.sum()
            budget=-log1p(-np.random.random())
            if budget>=span*(rate+.5*drift*span):
                area+=span*(penalty*abandon).sum()
                break
            dt=2*budget/(rate+sqrt(max(0.,rate*rate+2*drift*budget)))
            t+=dt
            area+=dt*(penalty*abandon).sum()
            draw=np.random.random()*(rate+drift*dt)
            channel=-1
            for j in range(3*m):
                i=j%m
                weight=arrivals[i]+slope[i]*dt if j<m else service[i] if j<2*m else abandon[i]
                if weight>0:
                    channel=j
                    draw-=weight
                    if draw<0:
                        break
            if channel<0:
                raise ArithmeticError("No active event")
            i=channel%m
            if channel<m:
                z[i]+=1
            else:
                z[i]-=1
                if channel>=2*m:
                    paid+=penalty[i]
    return paid,area,atom


def evaluate(model,policy):
    p=model["parameters"]
    staff=np.array(policy["staffing"],dtype=float)
    order=np.array(policy["priority"],dtype=np.int64)-1
    if policy["rule"]=="occupancy_table":
        grid=check_table(p,staff,policy)
    else:
        grid=(np.zeros((p["m"],1),dtype=np.int64),np.ones(p["m"],dtype=np.int64),
              np.zeros((1,p["ell"])), True)
    data=source.prepare(model)
    seeds=source.seed_sequence(model,"explicit-heldout",384)
    records=[path(*data,staff,order,*grid,seed) for seed in seeds]
    loss,area,atom=zip(*records)
    stats=source.statistics(data,staff,seeds,list(loss),list(area),list(atom))
    return dict(passed=True,feasibility_passed=True,optimality_passed=None,
                objective_sense="min",verified_estimate=stats["mean_cost"],
                estimated_confidence_interval_99=stats["policy_mean_confidence_interval"],
                verification_scope="Population law, independent continuous-time paths",
                objective_scope="population_expected_cost",
                estimate_verified=True, evaluation_paths=len(seeds))
