"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    from collections import defaultdict
    require(set(s) == {"state","service_index","discounted_mass"}, "Submit state, service_index and discounted_mass")
    T, due, late = d["days"], d["due_after"], d["late_tolerance"]
    size = due + late
    x, act, mass = s["state"], s["service_index"], s["discounted_mass"].astype("f8")
    require(x.dtype.kind in "iu" and act.dtype.kind in "iu" and x.shape == (len(mass),1+2*size)
            and act.shape == (len(mass),size) and mass.shape == (len(mass),)
            and mass.size > 0 and mass.min() >= 0, "Wrong state-action support")
    gamma = d["discount_numerator"]/d["discount_denominator"]
    require(abs(mass.sum()-1/(1-gamma)) <= 1e-5, "Wrong discounted occupation mass")
    dist = a["leg_length"].copy()
    for i in range(4):
        dist = np.minimum(dist,dist[:,i,None]+dist[None,i,:])
    travel = np.full((T,4,4),2*T+1,dtype=int)
    travel[:,range(4),range(4)] = 0
    for _ in range(2*T+1):
        for day in reversed(range(T)):
            later = travel[(day+1)%T]
            travel[day,:2,2:] = 1+later[:2,2:]
            for src,dest in a["daily_service"][day]:
                travel[day,src,2:] = np.minimum(travel[day,src,2:],1+later[dest,2:])
    initial = (0,d["initial_origin"],d["initial_destination"])+(-1,-1)*(size-1)
    balance = defaultdict(float,{initial:-1.})
    obj = 0.
    for state,route,weight in zip(x,act,mass):
        day = int(state[0])
        require(0<=day<T, "Wrong calendar day")
        nxt = (day+1)%T
        active = a["daily_service"][day]
        usage = np.zeros(len(active),int)
        carry = [-1,-1]*size
        balance[tuple(map(int,state))]+=weight
        for age,(pair,choice) in enumerate(zip(state[1:].reshape((size,2)),route)):
            cur,target = map(int,pair)
            if cur == -1:
                require(target == -1 and choice == -1, "Cannot dispatch a missing parcel")
                continue
            require(cur in (0,1) and target in (2,3), "Wrong parcel route")
            if choice != -1:
                require(0 <= choice < len(active) and active[choice,0] == cur, "Incompatible scheduled service")
                usage[choice] += 1
                cur = int(active[choice,1])
                require(cur in (0,1,target), "Incorrect terminal")
            if cur == target:
                obj += weight*(d["delivery_revenue"] - d["late_fee"]*max(0,age-due))
            elif age+travel[nxt,cur,target]-due >= late:
                obj -= weight*d["outsourcing_cost"]*dist[cur,target]
            else:
                require(age+1<size, "Shipment overdue")
                carry[2*age+2:2*age+4] = [cur,target]
        require((usage<=a["service_capacity"][day]).all(), "Service capacity exceeded")
        prob = a["arrival_mass"][nxt]/d["arrival_denominator"]
        balance[(nxt,)+tuple(carry)] -= gamma*weight*prob[0]
        for origin in (0,1):
            for dest in (2,3):
                key=(nxt,origin,dest)+tuple(carry[2:])
                balance[key] -= gamma*weight*prob[origin+1]*a["destination_mass"][nxt,origin,dest-2]/16
    require(sum(map(abs,balance.values()))<2e-5, "Discounted state balance violated")
    return result(obj)
