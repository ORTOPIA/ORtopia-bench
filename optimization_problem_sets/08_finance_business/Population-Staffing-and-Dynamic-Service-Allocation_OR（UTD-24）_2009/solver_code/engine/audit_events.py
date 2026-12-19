"""Check dispatch, continuous-event law, objective, and seed isolation independently of the table simulator."""
from bisect import bisect_right
from math import isclose, log1p, sqrt
from statistics import fmean
import numpy as np
from verify import audit_confidence, validate_instance


def require(ok,message):
    if not ok:
        raise ValueError(message)


def close(a,b):
    return isclose(float(a),float(b),rel_tol=1e-9,abs_tol=2e-7)


def allocation(z,table,order,cls,pools,mu):
    row=0
    for i,size in enumerate(table["radices"]):
        k=bisect_right(table["thresholds"][i,:size],z[i])-1
        if k<0:
            row=-1
            break
        row=row*int(size)+k
    fraction=float(table.get("reserve_fraction",1.0))
    require(0 < fraction <= 1,"invalid policy reservation fraction")
    used=([float(v)*fraction for v in table["allocations"][row]] if row>=0 else [0.]*len(cls))
    q=list(map(float,z))
    free=list(map(float,table["staffing"]))
    for j,v in enumerate(used):
        require(v>=0,"negative table dispatch")
        q[cls[j]]-=v;free[pools[j]]-=v
    require(min(q)>=-1e-9 and min(free)>=-1e-9,"table dispatch outside original state")
    for j in order:
        i,k=cls[j],pools[j]
        v=max(0.,min(q[i],free[k]))
        q[i]-=v;free[k]-=v;used[j]+=v
    service=[0.]*len(z)
    for j,x in enumerate(used):service[cls[j]]+=mu[j]*x
    return row,q,service


def replay(instance, table, order, ev, path, trace):
    p=instance["parameters"]
    rng=np.random.RandomState(int(ev["seeds"][path]))
    atoms=p["arrival_law"]["atoms"]
    masses=np.cumsum([x["weight"] for x in atoms])
    atom=int(np.searchsorted(masses,rng.random_sample()*masses[-1],side="right"))
    require(atom==ev["atom_indices"][path],"conditional intensity atom")
    a=atoms[atom]
    knots=sorted({t for item in atoms for t in item["knots"]})
    levels=np.column_stack([np.interp(knots,a["knots"],v) for v in zip(*a["rates"])]).tolist()
    cls=[v-1 for v in p["activity_class"]];pools=[v-1 for v in p["activity_pool"]]
    m=p["m"];z=[0]*m
    arrived=[0]*m;served=[0]*m;abandoned=[0]*m
    eventno=0;paid=comp=0.
    for seg,start in enumerate(knots[:-1]):
        t=start;end=knots[seg+1];left=levels[seg];right=levels[seg+1]
        slopes=[(b-a)/(end-start) for a,b in zip(left,right)]
        slope=sum(slopes)
        while t<end:
            row,waiting,service=allocation(z,table,order,cls,pools,p["mu"])
            impatience=[g*q for g,q in zip(p["gamma"],waiting)]
            prices=sum(h*v for h,v in zip(impatience,p["p"]))
            arrival=[l+(t-start)*s for l,s in zip(left,slopes)]
            rate=sum(arrival)+sum(service)+sum(impatience)
            h=-log1p(-rng.random_sample())
            if h >= (end-t)*(rate+.5*slope*(end-t)):
                comp+=(end-t)*prices
                break
            dt=2*h/(rate+sqrt(max(0.,rate*rate+2*slope*h)))
            require(0<=dt<=end-t+1e-9,"event outside hazard segment")
            t+=dt;comp+=dt*prices
            channels=[max(0.,l+s*dt) for l,s in zip(arrival,slopes)]+service+impatience
            level=rng.random_sample()*sum(channels)
            j=next(j for j,v in enumerate(np.cumsum(channels)) if v>level)
            kind,i=divmod(j,m)
            if trace is not None:
                tt,typ,cl=trace["events"][eventno]
                require(close(t,tt) and typ==kind and cl==i and row==trace["row_before_event"][eventno],"independent event trace or policy row mismatch")
            eventno+=1
            if kind==0:
                z[i]+=1;arrived[i]+=1
            else:
                require(z[i]>0,"departure from empty class")
                z[i]-=1
                if kind==1:served[i]+=1
                else:abandoned[i]+=1;paid+=p["p"][i]
    if trace is not None:
        require(len(trace["events"])==eventno==len(trace["row_before_event"]),"trace length")
    require(z==[n-x-y for n,x,y in zip(arrived,served,abandoned)],"population balance")
    require(close(paid,ev["abandonment_costs"][path]) and close(comp,ev["compensator_costs"][path]),"loss or compensator mismatch")
    return dict(path=path,events=eventno,seed=ev["seeds"][path])


def audit(instance,table,order,solution,prior_sol):
    validate_instance(instance["parameters"])
    result=solution["heldout"]["table"];ev=result["evaluation"]
    require(ev["paths"]==384 and len(set(ev["seeds"]))==384,"evaluation seed count")
    old=prior_sol["search"]
    prior_seeds=set(old["training_seeds"]+old["selection_seeds"]+prior_sol["evaluation"]["seeds"])
    from solver import seed_sequence
    prior_seeds.update(seed_sequence(instance,"explicit-selection-v1",64))
    prior_seeds.update(seed_sequence(instance,"explicit-heldout-v1",384))
    search=set(solution["search_seeds"]);select=set(solution["selection_seeds"])
    require(not (set(ev["seeds"]) & (select|search|prior_seeds)),"training/validation leakage")
    require(not (select & (prior_seeds|search)) and not (search & prior_seeds),"selection seed overlap")
    payroll=sum(x*y for x,y in zip(table["staffing"],instance["parameters"]["c"]))
    require(close(ev["mean_cost"],payroll+fmean(ev["abandonment_costs"])),"objective")
    ci=audit_confidence(instance["parameters"],ev,payroll,ev["abandonment_costs"])
    traces=[replay(instance,table,order,ev,index,result["trace"] if index==0 else None) for index in (0,191,383)]
    return dict(verified=True,policy_cost=ev["mean_cost"],policy_cost_99pct_ci=ci,independent_replays=traces)

