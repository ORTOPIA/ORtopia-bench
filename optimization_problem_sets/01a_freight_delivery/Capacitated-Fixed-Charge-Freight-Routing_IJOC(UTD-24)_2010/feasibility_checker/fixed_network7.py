"""P0007 registered large-instance feasibility checks."""

import numpy as np

def routeids(d,a):
    b,ns,nt=d['hubs_per_layer'],d['sources'],d['destinations'];o=a['origin'];t=a['destination'];n=len(o)
    v=np.arange(b);p=np.repeat(v,b);q=np.tile(v,b)
    l1=o[:,None]*b+p;l2=np.broadcast_to(ns*b+p*b+q,l1.shape);l3=ns*b+b*b+q*nt+t[:,None]
    direct=ns*b+b*b+b*nt+o*nt+t
    return l1,l2,l3,direct

def verify(d,a,s):
    # Keep direct at index b*b. Indices b*b+1 through b*b+b are
    # the new one-hub alternatives, after the original two-hub routes.
    b,ns,nt=d['hubs_per_layer'],d['sources'],d['destinations']
    n=len(a['demand'])
    route=s['route']
    cap=a['capacity']
    begin=ns*b+b*b+b*nt+ns*nt
    maxroute=b*b+(b if len(cap)>begin else 0)
    if route.shape!=(n,) or route.dtype.kind not in 'iu' or np.any((route<0)|(route>maxroute)):return dict(passed=False)
    route=route.astype(int)
    opened=np.unpackbits(s['opened'],count=len(cap)).astype(bool)
    loads=np.zeros_like(cap,dtype=float)
    def add(take,ids):
        np.add.at(loads,ids,a['demand'][take])
    o,t=a['origin'],a['destination']
    twostop=route<b*b
    p,q=np.divmod(route[twostop],b)
    add(twostop,o[twostop]*b+p)
    add(twostop,ns*b+p*b+q)
    add(twostop,ns*b+b*b+q*nt+t[twostop])
    direct=route==b*b
    add(direct,begin-ns*nt+o[direct]*nt+t[direct])
    short=route>b*b
    if short.any():
        p=route[short]-b*b-1
        add(short,o[short]*b+p)
        add(short,begin+p*nt+t[short])
    return dict(passed=bool(np.all(loads<=opened*cap+1.e-6)),
                objective=float(loads@a['unit_cost']+opened@a['fixed_cost']))
