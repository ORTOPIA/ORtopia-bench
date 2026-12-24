"""Integral shipments choose connected multileg schedules with flight capacities."""
import numpy as np
from scipy import sparse
from core import csc_model
def legs(desc,a):
    h,o,d=desc['banks'],desc['origins'],desc['destinations'];origin=a['origin'];destination=a['destination'];bank=np.arange(h)
    return origin[:,None]*h+bank,o*h+np.broadcast_to(bank,(len(origin),h)),o*h+h+bank*d+destination[:,None]
def structure(d,a):
    h=d['banks'];n=len(a['demand']);ids=a['cost'].argmin(axis=1);l=legs(d,a);loads=sum(np.bincount(x[np.arange(n),ids],weights=a['demand'],minlength=len(a['capacity'])) for x in l)
    return dict(three_connected_legs_per_path=bool(np.all(l[0]<l[1]) and np.all(l[1]<l[2])),multiple_routes=h>=3,
                cheapest_choices_exceed_flight_capacity=bool(np.any(loads>a['capacity'])),varied_shipping_costs=bool(np.ptp(a['cost'])>0))
def build(env,d,a):
    n=len(a['demand']);h=d['banks'];e=n*h;caps=a['capacity']
    col=np.arange(e,dtype='i4');r=np.r_[np.repeat(np.arange(n,dtype='i4'),h),*(n+x.ravel() for x in legs(d,a)),np.arange(n,dtype='i4')]
    c=np.r_[np.tile(col,4),e+np.arange(n,dtype='i4')]
    A=sparse.csc_matrix((np.ones(len(c)),(r,c)),shape=(n+len(caps),e+n))
    obj=np.r_[(a['yield_per_unit'][:,None]-a['cost']).ravel(),-a['unserved_penalty']]
    return csc_model(env,A,obj,np.r_[np.full(n,b'='),np.full(len(caps),b'<')],np.r_[a['demand'],caps],np.full(e+n,b'I'),maximize=True),None,lambda x:dict(route_flow=np.rint(x[:e]).reshape(n,h).astype('i2'),rejected=np.rint(x[e:]).astype('i2'))
def verify(d,a,s):
    flow=s['route_flow'];rej=s['rejected'];caps=a['capacity']
    usage=sum(np.bincount(x.ravel(),weights=flow.ravel(),minlength=len(caps)) for x in legs(d,a))
    obj=((a['yield_per_unit'][:,None]-a['cost']).astype('i8')*flow).sum()-(a['unserved_penalty'].astype('i8')*rej).sum()
    return dict(passed=bool(flow.min()>=0 and rej.min()>=0 and np.all(usage<=caps) and np.array_equal(flow.sum(axis=1)+rej,a['demand'])),objective=float(obj))
