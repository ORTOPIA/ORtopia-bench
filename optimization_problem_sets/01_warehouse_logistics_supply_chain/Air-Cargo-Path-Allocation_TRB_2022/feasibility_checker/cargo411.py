"""P0411 registered large-instance feasibility checks."""

import numpy as np

def legs(desc,a):
    h,o,d=desc['banks'],desc['origins'],desc['destinations'];origin=a['origin'];destination=a['destination'];bank=np.arange(h)
    return origin[:,None]*h+bank,o*h+np.broadcast_to(bank,(len(origin),h)),o*h+h+bank*d+destination[:,None]

def verify(d,a,s):
    flow=s['route_flow'];rej=s['rejected'];caps=a['capacity']
    usage=sum(np.bincount(x.ravel(),weights=flow.ravel(),minlength=len(caps)) for x in legs(d,a))
    obj=((a['yield_per_unit'][:,None]-a['cost']).astype('i8')*flow).sum()-(a['unserved_penalty'].astype('i8')*rej).sum()
    return dict(passed=bool(flow.min()>=0 and rej.min()>=0 and np.all(usage<=caps) and np.array_equal(flow.sum(axis=1)+rej,a['demand'])),objective=float(obj))
