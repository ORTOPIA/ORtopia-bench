"""Source equations (1)--(7): continuous-time staffing-policy search and independent evaluation.

Run: python solver.py case.json solution.json --seconds 90
No fluid approximation, population cap or time-step discretization is used.
"""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import time
import numpy as np
from numba import njit


def prepare(instance):
    p = instance["parameters"]
    horizon = float(p["T"])
    m, r, ell = (int(p[name]) for name in ("m", "r", "ell"))
    cls = np.asarray(p["activity_class"], dtype=np.int64) - 1
    pool = np.asarray(p["activity_pool"], dtype=np.int64) - 1
    mu, gamma, penalty, price = [np.asarray(p[name], dtype=float) for name in ("mu", "gamma", "p", "c")]
    if (len(cls) != ell or len(pool) != ell or len(mu) != ell or len(gamma) != m or len(penalty) != m
            or len(price) != r or np.any(cls < 0) or np.any(cls >= m) or np.any(pool < 0) or np.any(pool >= r)
            or not math.isfinite(horizon) or horizon <= 0 or any(not np.all(np.isfinite(v)) for v in (mu,gamma,penalty,price))
            or np.any(mu <= 0) or np.any(gamma <= 0) or np.any(penalty < 0) or np.any(price < 0)
            or float(p["poisson_clock_law"]["rate"]) != 1):
        raise ValueError("Invalid population-model inputs")
    atoms = p["arrival_law"]["atoms"]
    knots = np.array(sorted({float(t) for atom in atoms for t in atom["knots"]}))
    if len(knots)<2 or knots[0] != 0 or knots[-1] != horizon:
        raise ValueError("Invalid intensity time domain")
    weights = np.asarray([float(atom["weight"]) for atom in atoms])
    if not np.all(np.isfinite(weights)) or np.any(weights <= 0):
        raise ValueError("Invalid mixture weights")
    rates = np.empty((len(atoms), len(knots), m))
    for a, atom in enumerate(atoms):
        kts = np.asarray(atom["knots"], dtype=float)
        vals = np.asarray(atom["rates"], dtype=float)
        if (vals.shape != (len(kts),m) or not np.all(np.isfinite(vals)) or np.any(vals < 0)
                or not np.all(np.diff(kts)>0) or kts[0]!=0 or kts[-1]!=horizon):
            raise ValueError("Invalid piecewise affine intensity")
        for i in range(m):
            rates[a,:,i] = np.interp(knots,kts,vals[:,i])
    return knots, rates, np.cumsum(weights), cls, pool, mu, gamma, penalty, price


@njit
def simulate(knots, rates, cumulative, cls, pool, mu, gamma, penalty, price, staff, order, seed, capture):
    """Invert the integrated jump hazard exactly on each affine segment, then mark the jump."""
    np.random.seed(seed)
    atom = np.searchsorted(cumulative, np.random.random()*cumulative[-1], side="right")
    m = len(gamma)
    z = np.zeros(m, dtype=np.int64)
    queue = np.empty(m)
    free = np.empty(len(staff))
    service = np.empty(m)
    arrival = np.empty(m)
    slope = np.empty(m)
    events = []
    paid = 0.
    compensator = 0.
    for h in range(len(knots)-1):
        start, end = knots[h], knots[h+1]
        t = start
        slope_sum = 0.
        for i in range(m):
            slope[i] = (rates[atom,h+1,i]-rates[atom,h,i])/(end-start)
            slope_sum += slope[i]
        while t < end:
            free[:] = staff
            queue[:] = z
            service[:] = 0
            for j in order:
                i, k = cls[j], pool[j]
                allocation = min(queue[i], free[k])
                free[k] -= allocation
                queue[i] -= allocation
                service[i] += mu[j]*allocation
            rate_now = 0.
            cost_rate = 0.
            for i in range(m):
                arrival[i] = rates[atom,h,i] + slope[i]*(t-start)
                rate_now += arrival[i] + service[i] + gamma[i]*queue[i]
                cost_rate += penalty[i]*gamma[i]*queue[i]
            span = end-t
            hazard = span*(rate_now+0.5*slope_sum*span)
            threshold = -math.log1p(-np.random.random())
            if threshold >= hazard or hazard <= 0:
                compensator += cost_rate*span
                break
            discriminant = max(0., rate_now*rate_now + 2*slope_sum*threshold)
            denominator = rate_now + math.sqrt(discriminant)
            dt = 2*threshold/denominator if denominator else 0.
            t += dt
            compensator += cost_rate*dt
            selector = np.random.random()*(rate_now+slope_sum*dt)
            selected = -1
            last_positive = -1
            for channel in range(3*m):
                i = channel % m
                if channel < m:
                    intensity = max(0.,arrival[i]+slope[i]*dt)
                elif channel < 2*m:
                    intensity = service[i]
                else:
                    intensity = gamma[i]*queue[i]
                if intensity>0:
                    last_positive = channel
                selector -= intensity
                if selector<0:
                    selected = channel
                    break
            if selected<0:
                selected=last_positive
            if selected<0:
                raise ArithmeticError("No positive event rate")
            kind, index = selected//m, selected%m
            if kind==0:
                z[index]+=1
            else:
                if z[index] <= 0:
                    raise ArithmeticError("Departure from empty class")
                z[index]-=1
                if kind==2:
                    paid+=penalty[index]
            if capture:
                events.append((t,kind,index))
    return paid,compensator,atom,events


def seed_sequence(instance,stage,n):
    key=f"{instance.get('case_id',instance.get('id'))}|{instance.get('seed',0)}|{stage}"
    start=int.from_bytes(sha256(key.encode("utf8")).digest()[:4],"little")
    return [(start+i)%2**32 for i in range(n)]


def run_panel(data,b,order,seeds,trace=False):
    b=np.asarray(b,dtype=float)
    order=np.asarray(order,dtype=np.int64)
    if (b.shape!=data[-1].shape or not np.all(np.isfinite(b)) or np.any(b<0)
            or sorted(order.tolist())!=list(range(len(data[3])))):
        raise ValueError("Invalid nonanticipating policy")
    losses,areas,atoms=[],[],[]
    sample=None
    for idx,seed in enumerate(seeds):
        capture=trace and idx==0
        loss,area,a,events=simulate(*data,b,order,seed,capture)
        losses.append(loss);areas.append(area);atoms.append(a)
        if capture:
            sample=dict(seed=seed,atom_index=a,events=[[t,int(kind),int(i)] for t,kind,i in events])
    return losses,areas,atoms,sample


def statistics(data,b,seeds,losses,areas,atoms):
    """Two-sided finite-sample empirical Bernstein bound on held-out counted losses.

    N is bounded stochastically by a Poisson(M) variable conditional on every intensity atom.
    Truncate counted cost at p_max*h, then bound its omitted expectation with a Chernoff tail.
    """
    kt,rate,cum,_,_,_,_,p,c=data
    masses=np.sum((rate[:,1:,:]+rate[:,:-1,:])*.5*np.diff(kt)[None,:,None],axis=(1,2))
    M=float(np.max(masses))
    h=max(1,math.ceil(M+12*math.sqrt(M+1)+50))
    B=float(p.max())*h
    ratio=M/h
    if ratio>0:
        log_tail=-M+h*(1+math.log(ratio))
        discarded=p.max()*M*math.exp(max(-700.,log_tail))
    else:
        discarded=0.
    values=np.minimum(np.asarray(losses),B)
    n=len(seeds)
    if n<2:
        raise ValueError("At least two independent trajectories required")
    alpha=.01
    L=math.log(4/alpha)
    rad=math.sqrt(2*float(np.var(values,ddof=1))*L/n)+7*B*L/(3*(n-1))
    staffing=float(np.dot(c,b))
    deterministic_upper=staffing+float(np.average(masses,weights=np.diff(np.r_[0.,cum])))*float(p.max())
    lo=staffing+max(0.,float(values.mean())-rad)
    hi=min(deterministic_upper,staffing+float(values.mean())+rad+discarded)
    return dict(paths=n,seeds=seeds,atom_indices=atoms,abandonment_costs=losses,compensator_costs=areas,
                personnel_cost=staffing,mean_cost=staffing+float(np.mean(losses)),
                mean_compensator_cost=staffing+float(np.mean(areas)),
                standard_error=float(np.std(losses,ddof=1)/math.sqrt(n)),
                confidence=.99,policy_mean_confidence_interval=[lo,hi],
                confidence_method="Two-sided empirical Bernstein on independently sampled truncated abandonment charges, plus Poisson excess bound. Per-policy interval, conditional on frozen staffing and priority.",
                truncation_arrivals=h,poisson_mean_cap=M,truncation_cost=B,
                truncation_expected_excess_upper=float(discarded),deterministic_policy_upper=deterministic_upper)


def evaluate(instance,staffing,priority,paths,seed):
    data=prepare(instance)
    seeds=[(int(seed)+j)%2**32 for j in range(paths)]
    losses,areas,atoms,trace=run_panel(data,staffing,priority,seeds,True)
    return statistics(data,staffing,seeds,losses,areas,atoms),trace


def select_policy(data,instance,train,validation,stop):
    knots,rates,cum,cls,pool,mu,gamma,p,c=data
    weights=np.diff(np.r_[0.,cum])
    means=((rates[:,:-1]+rates[:,1:])*.5*np.diff(knots)[None,:,None]).sum(axis=1)/knots[-1]
    lam=np.average(means,axis=0,weights=weights)
    num_services=np.bincount(pool,minlength=len(c))
    orders=[]
    for key in (lambda j:(num_services[pool[j]],-p[cls[j]]*mu[j],j),
                lambda j:(-p[cls[j]]*mu[j],num_services[pool[j]],j),
                lambda j:(-p[cls[j]]*gamma[cls[j]],-mu[j],j),
                lambda j:(-mu[j],-p[cls[j]],j),
                lambda j:(j,)):
        order=tuple(sorted(range(len(cls)),key=key))
        if order not in orders: orders.append(order)
    allocations=[]
    for jorder in orders:
        workload=np.zeros(len(c))
        for i in range(len(p)):
            options=[j for j in jorder if cls[j]==i]
            if options:
                j=options[0]
                workload[pool[j]]+=lam[i]/mu[j]
        allocations.append(workload)
    candidates={}
    def score(staff,ordr):
        b=tuple(float(v) for v in np.maximum(0,np.asarray(staff,dtype=float)))
        key=(b,ordr)
        if key in candidates:return
        l,a,_,_=run_panel(data,b,ordr,train)
        # Counts and compensators both estimate the same source expectation (5).
        candidates[key]=float(np.dot(c,b)+(.35*np.mean(l)+.65*np.mean(a)))
    for o,load in zip(orders,allocations):
        for scale in (.72,.9,1.,1.1):
            score(load*scale,o)
    score(np.zeros(len(c)),orders[0])
    rng=np.random.default_rng(seed_sequence(instance,"proposal",1)[0])
    for width in (3.,1.5):
        if time.monotonic()>stop:break
        leader=min(candidates,key=candidates.get)
        for axis in range(len(c)):
            for sign in (-1,1):
                b=np.array(leader[0]);b[axis]+=sign*width
                score(b,leader[1])
            if time.monotonic()>stop:break
        for _ in range(8):
            if time.monotonic()>stop:break
            score(np.array(leader[0])+rng.normal(0,width,size=len(c)),leader[1])
    shortlist=sorted(candidates,key=candidates.get)[:4]
    validation_costs=[]
    for b,o in shortlist:
        l,a,_,_=run_panel(data,b,o,validation)
        validation_costs.append(float(np.dot(c,b)+.35*np.mean(l)+.65*np.mean(a)))
    idx=int(np.argmin(validation_costs))
    return shortlist[idx],dict(training_seeds=train,selection_seeds=validation,training_candidates=len(candidates),
                              selection_shortlist=[dict(staffing=list(b),priority=list(o),estimated_cost=cost)
                                                   for (b,o),cost in zip(shortlist,validation_costs)])


def solve(instance,seconds=90):
    start=time.monotonic()
    data=prepare(instance)
    train=seed_sequence(instance,"training",10)
    validation=seed_sequence(instance,"selection",24)
    test=seed_sequence(instance,"heldout",384)
    if len(set(train+validation+test))!=len(train)+len(validation)+len(test):
        raise ValueError("Replicate seed collision")
    (staff,order),search=select_policy(data,instance,train,validation,start+.50*seconds)
    losses,areas,atoms,trace=run_panel(data,staff,order,test,True)
    ev=statistics(data,staff,test,losses,areas,atoms)
    return dict(case_id=instance.get("case_id",instance.get("id")),model_scope="original_continuous_time_population_equations_1_to_7",
                claim="admissible_policy_expected_cost_estimate",objective_sense="min",value=ev["mean_cost"],
                policy=dict(staffing=list(staff),priority=list(order),
                            rule="At each source jump, reassign in the fixed zero-based activity order, taking the minimum of residual class headcount and residual pool staffing. Hold until the next jump."),
                search=search,evaluation=ev,trace=trace,solve_wall_seconds=time.monotonic()-start,
                global_optimality_proved=False)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance",type=Path);cli.add_argument("output",type=Path)
    cli.add_argument("--seconds",type=int,default=90)
    args=cli.parse_args()
    case=json.loads(args.instance.read_bytes())
    ans=solve(case,args.seconds)
    ans["input_sha256"]=sha256(args.instance.read_bytes()).hexdigest()
    ans["solver_sha256"]=sha256(Path(__file__).read_bytes()).hexdigest()
    pending=args.output.with_suffix(".pending")
    pending.write_text(json.dumps(ans,ensure_ascii=False,allow_nan=False),encoding="utf8")
    pending.replace(args.output)

