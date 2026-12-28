"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details

class Infeasible(ValueError):
    """An identified decision contradicts a mathematical constraint."""

def need(ok, message):
    if not ok:
        raise ValueError(message)

def support(ok, why):
    if not ok:
        raise Unsupported(why)

def fraction(x):
    if isinstance(x, dict):
        need(x.keys() <= {"fraction", "decimal"} and "fraction" in x, "Expected a rational decision")
        q = fraction(x["fraction"])
        if "decimal" in x:
            need(close(q, x["decimal"]), "Conflicting fraction and decimal fields")
        return q
    need(type(x) in (int, float, str), "Expected a number")
    return Q(str(x))

def close(x, y):
    return type(y) in (int, float) and math.isfinite(y) and math.isclose(float(x), y, rel_tol=2e-9, abs_tol=2e-9)

def check_fields(v, required, allowed=()):
    missing = sorted(required - v.keys())
    extra = sorted(v.keys() - (required | set(allowed)))
    if missing or extra:
        def describe(fields):
            return ", ".join(str(k)[:100] for k in fields[:12]) or "none"
        raise Unsupported(
            f"Unrecognized policy representation. Missing ({len(missing)}): {describe(missing)}. "
            f"Unexpected ({len(extra)}): {describe(extra)}.",
            missing=missing[:30], unexpected=extra[:30], missing_count=len(missing),
            unexpected_count=len(extra), required=sorted(required), optional=sorted(allowed))

def number(q):
    return {"fraction": str(q), "decimal": float(q)}

def exact(q):
    return {"value": str(q), "value_decimal": float(q)}

def compare(x, y):
    if type(x) is dict:
        need(type(y) is dict and x.keys() == y.keys(), "Wrong evaluation fields")
        for field in x:
            compare(x[field], y[field])
    elif type(x) is list:
        need(type(y) is list and len(x) == len(y), "Wrong evaluation shape")
        for a, b in zip(x, y):
            compare(a, b)
    elif type(x) is float:
        need(close(x, y), "Incorrect reported evaluation")
    else:
        need(type(x) is type(y) and x == y, "Incorrect reported evaluation")

def public_check(instance, solution, row, scratch):
    if not __debug__:
        raise RuntimeError("Enable assertions for this verifier")
    d = json.loads(instance.read_bytes())
    case = d.get("case", d.get("id", d.get("instance_id")))
    if row.get("instance_id") is not None:
        need(row["instance_id"] == case, "Wrong instance identifier")
    if "instance_sha256" in row:
        need(hashlib.sha256(instance.read_bytes()).hexdigest() == row["instance_sha256"], "Input identity mismatch")
    v = row.get("variables")
    need(isinstance(v, dict) and v and any(x is not None for x in v.values()), "Missing decisions")
    support(not (row.keys() & {"actions", "decisions", "decision_values", "policy"}), "Multiple policy representations")
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    try:
        if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
            if (submitted.get("value_type") == "scalar" and type(submitted["value"]) in (int,float)
                    and isinstance(value, dict) and set(value) == {"value","value_decimal"}):
                need(close(value["value_decimal"], submitted["value"]), "Incorrect scalar cost")
            else:
                compare(value, submitted["value"])
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except (TypeError, ValueError, ArithmeticError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective)
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def _positive_control(d, tau, radii, label):
    zones=d['zones']
    support(type(radii) is list and len(radii)==len(zones),f'{label}: expected one radius per zone')
    interval=fraction(tau)
    minimum=max(Q(4,z['initial_demand_count']) for z in zones)
    # A JSON binary64 rendering of a rational endpoint may round down
    # (e.g. 4/3). Only accept the exact nearest binary64 in that case.
    if interval<minimum and type(tau) is float and tau==float(minimum):
        interval=minimum
    if not minimum<=interval<=fraction(d['horizon']):
        raise Infeasible(f'{label}: pooling interval {tau} violates (37), lower bound {minimum}')
    for j,r in enumerate(radii):
        value=fraction(r)
        if not 0<=value<=1:
            raise Infeasible(f'{label}: zone {j} radius violates (37)')
        support(value>0,f'{label}: (30) does not specify a conditional distance at radius zero')
    return interval


def _constant_response(z, radius, tau):
    # For D=1 the regularized beta CDF I_r(k,N-k+1) is exactly a
    # binomial tail. The weighted sum increases continuously from 0 to 1.
    demand=z['initial_demand_count'];vehicles=demand+z['excess_supply_count']
    weights=[Q(0)]*demand
    for i in range(demand):
        ratio=Q(i,vehicles)
        for k in range(i):
            weights[k]+=ratio**k*(1-ratio)/demand
        weights[i]+=ratio**i/demand

    def tails(n,r):
        total=Q(1)
        for k in range(demand+1):
            total-=math.comb(n,k)*r**k*(1-r)**(n-k)
            yield total
    def success(r):
        return sum(w*y for w,y in zip(weights,tails(vehicles,r)))

    # The submitted rule declares exact roots. Check that each numeric
    # radius brackets its root within one binary64 rounding cell.
    x=float(radius)
    support(0<x<=1,'Expected a positive numeric radius in (0,1]')
    lo=(Q(x)+Q(math.nextafter(x,0.)))/2
    hi=min(Q(1),(Q(x)+Q(math.nextafter(x,math.inf)))/2)
    target=tau/4
    support(success(lo)<=target<=success(hi),'Submitted radius does not encode the claimed constant-count root')
    # Average conditional distance at each rank. At the two enclosing
    # radii it bounds the exact conditional mean by monotone truncation.
    def moment(r):
        shifted=list(tails(vehicles+1,r))[1:]
        return sum(w*Q(k+1,vehicles+1)*a/b
                   for k,(w,a,b) in enumerate(zip(weights,shifted,tails(vehicles,r))))
    return moment(lo),moment(hi)


def _continuous_policy(d,v):
    zones=d['zones'];horizon=fraction(d['horizon'])
    support(d.get('dimension')==1 and d.get('arrival_count_rate')=='initial_demand_count/4 for both types'
            and all('demand_rate' not in z and 'supply_rate' not in z for z in zones),
            'Expected equal constant arrival rates and a one-dimensional zone profile')
    need(zones and horizon>0 and all(type(z['initial_demand_count']) is int and z['initial_demand_count']>0
         and type(z['excess_supply_count']) is int and z['excess_supply_count']>=0 and z['volume_eighths']>0
         for z in zones),'Invalid zone data')
    if v.get('type')=='piecewise_constant':
        check_fields(v,{'type','breakpoints','tau','r'})
        times=list(map(fraction,v['breakpoints']))
        support(len(times)>=2 and len(times)==len(v['tau'])+1==len(v['r'])+1
                and times[0]==0 and times[-1]==horizon and all(x<y for x,y in zip(times,times[1:])),
                'Control intervals must partition the entire planning horizon')
        for i,(tau,row) in enumerate(zip(v['tau'],v['r'])):
            _positive_control(d,tau,row,f'interval {i}')
        # This is an instance convention, not a change to the source rank sums.
        # At M=1, M'=lambda*V-p/tau >= 0 by (37). M'<=lambda*V everywhere.
        # The linear interpolant of the integer CDFs stays in [0,1] and is
        # Lipschitz on the covered grid, so the trajectory exists throughout.
        support(d.get('density_grid')=='counts 1 through 24; linear interpolation',
                'Equation (30) needs a count convention for nonstationary trajectories')
        support(all(z['initial_demand_count']*(1+horizon/4)<=24 for z in zones),
                'The no-service bound leaves the registered interpolation grid')
        return ('Piecewise controls (37), continuous count paths within [1,24] using the input linear '
                'interpolation, and constant nonnegative supply surplus by (36). Cost not certified.',None,None)
    check_fields(v,{'tau','radii','radius_rule'})
    support(v['radius_rule']=='Constant unique roots p_z(r_z)=tau/4 at initial counts; radii listed numerically.',
            'Partial radii need a specified response or trajectory rule')
    tau=_positive_control(d,v['tau'],v['radii'],'constant control')
    support(tau<=4,'Constant-count response requires a probability at most one')
    # p=tau/4 forces both derivatives to zero at every integer initial
    # count. No interpolation is used by this policy.
    low=high=Q(0)
    for z,radius in zip(zones,v['radii']):
        m=z['initial_demand_count']
        support(m+z['excess_supply_count']<=128,'Rank table too large for the exact finite-sum adapter')
        left,right=_constant_response(z,radius,tau)
        waiting=Q(8*m,z['volume_eighths'])*(1-tau/8)
        base=2*m+z['excess_supply_count']+horizon*waiting
        low+=base+horizon*m*left/8
        high+=base+horizon*m*right/8
    support(close(low,float(high)),'Objective enclosure too wide for comparison')
    value=float((low+high)/2)
    return ('Exact rational rank probabilities bracket every declared radius. Both counts remain integer '
            'and constant by (36). Terminal, waiting and conditional travel costs checked.',value,value)


def evaluate(d, v, instance, solution, scratch):
    if 'tau' in v or 'radii' in v or 'breakpoints' in v:
        return _continuous_policy(d,v)
    check_fields(v, {"shared_pooling_interval", "full_radius_fraction"}, {"rule"})
    tau, radius = fraction(v["shared_pooling_interval"]), fraction(v["full_radius_fraction"])
    need(tau > 0 and tau <= fraction(d["horizon"]) and 0 <= radius <= 1, "Invalid pooling interval or radius")
    variable=any("demand_rate" in z for z in d["zones"])
    for z in d["zones"]:
        initial,extra=z["initial_demand_count"],z["excess_supply_count"]
        need(z["volume_eighths"]>0 and initial>0 and extra>=0, "Invalid zonal profile")
        arrivals=z["demand_rate"] if variable else [Q(initial,4)]
        supply=z["supply_rate"] if variable else arrivals
        need(len(arrivals)==len(supply)==(4 if variable else 1), "Incomplete arrival profiles")
        for x,y in zip(arrivals,supply,strict=True):
            # Rate vectors are zone counts per unit time, i.e. lambda times volume.
            need(Q(str(x))*tau>=1, "Pooling interval violates (37)")
            support(Q(str(y))>=Q(str(x)), "Supply ordering requires an explicit density path")
    if variable or tau!=4 or radius!=1:
        support(radius==1, "A partial radius needs a complete matching response trajectory")
        # At full radius the success probability is one. The demand count
        # at time s within each constant-rate interval is the convex blend
        # exp(-s/tau)*m(0)+(1-exp(-s/tau))*tau*arrivals. It remains positive.
        # The difference n-m has derivative supply-arrivals and starts >=0.
        return "All shared pooling bounds, full-radius policy and nonnegative continuous state paths. Cost not evaluated.", None, None
    from model import matching
    value, low, high, _, _ = matching(d)
    need(low <= value <= high, "Inconsistent constant-state matching cost")
    return "Full-radius stationary matching, travel, waiting and terminal cost", exact(value), float(value)
