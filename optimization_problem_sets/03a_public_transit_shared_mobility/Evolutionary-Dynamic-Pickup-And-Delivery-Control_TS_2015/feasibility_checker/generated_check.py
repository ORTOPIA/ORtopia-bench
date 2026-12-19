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
    from insertion484 import initial, advance, cost, point
    a = dict(a)
    J, K = d["early_branches"], d["terminal_branches"]
    depth = d["decision_epochs"]-3
    sizes = {"root":(3,),"middle":(J,3),"last":(J,K,3),"extra":(J,K,2**(depth+1)-2,3)}
    require(set(s)==set(sizes) and all(s[key].shape==shape and s[key].dtype.kind in "iu"
            for key,shape in sizes.items()), "Submit one vehicle and two insertion positions at every reachable history")
    def update(state,minutes,request,action):
        fleet = tuple(advance(car,int(minutes)) for car in state) if minutes else state
        i,p,q = map(int,action)
        require(0<=i<len(fleet), "Vehicle out of range")
        pos,load,old = fleet[i]
        require(0<=p<=q<=len(old), "Invalid insertion positions")
        route = old[:p]+((point(request[0]),1),)+old[p:q]+((point(request[1]),-1),)+old[q:]
        occupied = load
        for _,change in route:
            occupied += change
            require(0<=occupied<=a["capacity"][i], "Capacity violated during route")
        require(occupied==0,"Unfinished passengers")
        return fleet[:i]+((pos,load,route),)+fleet[i+1:]
    fleet = initial(a)
    baseline = sum(map(cost,fleet))
    root = update(fleet,0,a["root"],s["root"])
    expected = 0.
    for j in range(J):
        mid = update(root,a["first_interval"][j],a["mid"][j],s["middle"][j])
        for k in range(K):
            last = update(mid,a["second_interval"][j],a["last"][j,k],s["last"][j,k])
            states = [(last,1.)]
            for level in range(depth):
                expanded = []
                prob = a["extra_weight"][j,k,level].astype(float)
                prob /= prob.sum()
                offset = 2**(level+1)-2
                for prefix,(state,mass) in enumerate(states):
                    for branch in (0,1):
                        action = s["extra"][j,k,offset+2*prefix+branch]
                        request = a["extra_request"][j,k,level,branch]
                        nxt = update(state,a["extra_interval"][j,k,level],request,action)
                        expanded.append((nxt,mass*prob[branch]))
                states = expanded
            value = sum(mass*(sum(map(cost,state))-baseline) for state,mass in states)
            expected += value * a["wmid"][j]/a["wmid"].sum()*a["wlast"][j,k]/a["wlast"][j].sum()
    return result(expected,"nonanticipative_terminal_insertion_cost")
