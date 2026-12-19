"""P0015 registered large-instance feasibility checks."""

import numpy as np

def operating_day(d, a, w):
    n, ni = d['routes'], d['itineraries']
    live, ns = a['live'][w], a['ns'][w]
    base = live[a['r_base']]
    active = np.flatnonzero(np.bincount(a['i_base'][base], minlength=ni))
    active_mask = np.zeros(ni, dtype=bool)
    active_mask[active] = True
    y = np.flatnonzero(base & ~ns[a['r_base']])
    ins = np.flatnonzero(a['in_open'][w] & live[a['in_r']] & active_mask[a['in_i']])
    has_in = np.bincount(a['in_r'][ins], minlength=n) > 0
    b = y[has_in[a['r_base'][y]]]
    arcs = np.flatnonzero(a['arc_open'][w] & live[a['arc_from']] & live[a['arc_to']])
    outgoing = np.unique(a['arc_from'][arcs])
    incoming = np.unique(a['arc_to'][arcs])
    return (np.flatnonzero(ns), y, ins, b, arcs, np.flatnonzero(has_in & ~ns), outgoing, incoming, active)

def verify(d, arrays, solution):
    a = dict(arrays) if hasattr(arrays,'files') else arrays
    v = np.asarray(solution['decisions'])
    ni, n = d['itineraries'], d['routes']
    if v.ndim != 1 or not np.isfinite(v).all():
        return dict(passed=False, objective=0.0)
    peak = 0.

    def violation(residual):
        nonlocal peak
        peak = max(peak,float(np.max(residual,initial=0.)))

    def route_sum(indices, values, count=n):
        return np.bincount(indices, weights=values, minlength=count)

    violation(-v)
    violation(v-1)
    violation(abs(v-np.rint(v)))
    x, at = v[:ni], ni
    violation(x.sum()-d['fleet'])
    violation(abs(route_sum(a['r_base'],x[a['i_base']])-1))
    objective = float(x @ a['staff_cost'])
    for w,mass in enumerate(a['weights']/a['weights'].sum()):
        ns,y,ins,b,arcs,bal,out,inc,active = operating_day(d,a,w)
        segments = []
        for idx in (ns,y,ins,b,arcs):
            segments.append(v[at:at+len(idx)])
            at += len(idx)
        unstaffed, external, insert, remove, chain = segments
        supplied = route_sum(ns,unstaffed)+route_sum(a['r_base'][y],external)
        added = route_sum(a['in_r'][ins],insert)
        violation(abs(supplied[ns]+added[ns]-1))
        violation(abs(added[bal]-route_sum(a['r_base'][b],remove)[bal]))
        for endpoint in (a['arc_from'],a['arc_to']):
            violation(route_sum(endpoint[arcs],chain)-supplied)
        workload = (route_sum(a['i_base'][y],external,ni)+route_sum(a['in_i'][ins],insert,ni)
                    +route_sum(a['i_base'][b],remove,ni))
        violation(workload-x)
        cost = np.dot(d['dispatch_cost']+a['route_cost'],supplied)
        cost += np.dot(a['insertion_cost'][w,ins],insert)
        cost -= np.dot(a['removal_credit'][w,y],external)+np.dot(a['removal_credit'][w,b],remove)
        cost += np.dot(a['link_cost'][w,arcs]-d['dispatch_cost'],chain)
        objective += mass*cost
    return dict(passed=bool(at==len(v) and peak <= 1e-5), objective=float(objective),max_violation=peak)
