"""P0007 registered large-instance feasibility checks."""

import numpy as np

def routeids(d,a):
    b,ns,nt=d['hubs_per_layer'],d['sources'],d['destinations'];o=a['origin'];t=a['destination'];n=len(o)
    v=np.arange(b);p=np.repeat(v,b);q=np.tile(v,b)
    l1=o[:,None]*b+p;l2=np.broadcast_to(ns*b+p*b+q,l1.shape);l3=ns*b+b*b+q*nt+t[:,None]
    direct=ns*b+b*b+b*nt+o*nt+t
    return l1,l2,l3,direct

def verify(d,a,s):
    l1,l2,l3,direct=routeids(d,a);n,h=l1.shape;choice=s['route'];open_=np.unpackbits(s['opened'],count=len(a['capacity'])).astype(bool)
    isvia=choice<h;r=np.flatnonzero(isvia);idx=choice[r];weights=a['demand'];arcs=[l[r,idx] for l in (l1,l2,l3)]+[direct[~isvia]]
    loads=sum(np.bincount(v,weights=(weights[r] if j<3 else weights[~isvia]),minlength=len(open_)) for j,v in enumerate(arcs))
    return dict(passed=bool(np.all((choice>=0)&(choice<=h)) and np.all(loads<=open_*a['capacity']+1e-6)),
                objective=float(loads@a['unit_cost']+open_@a['fixed_cost']))
