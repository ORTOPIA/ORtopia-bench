"""P0046 registered large-instance feasibility checks."""

import numpy as np

def slot(d,a,bank,arrival):
    F=a['destination'].shape[1]
    leg=a['rotations'][:,bank]%F
    station=(a['destination'][bank,leg] if arrival else leg//d['departures_per_type']%d['airports'])
    return (((bank*d['airports']+station.astype('int32'))*2+int(arrival))*d['phases']
            +a['actual'][:,bank])

def verify(d,data,s):
    a=dict(data) if hasattr(data,'files') else data
    required=np.flatnonzero(a['required']>=0)
    assign,ground,z,y=[s[v] for v in ('assign','ground','route','cancel')]
    if (any(not np.isfinite(v).all() for v in (assign,ground,z,y)) or
            tuple(map(len,(assign,ground,z,y)))!=(len(a['cost']),len(required),d['rotations'],a['cancel_price'].size)):
        return dict(passed=False,objective=0.)
    worst=0.

    def le(res):
        nonlocal worst
        worst=max(worst,float(np.max(res,initial=0.)))

    for v in (assign,ground,z,y):
        v=v.astype(float)
        le(-v)
        le(v-1)
        le(abs(v-np.rint(v)))
    if any(v.ndim!=1 for v in (assign,ground,z,y)):
        return dict(passed=False)
    assign,ground,z,y=(v.astype(float) for v in (assign,ground,z,y))
    workload=np.bincount(a['aircraft'],weights=assign,minlength=d['aircraft'])
    le(workload-1)
    checks=a['required'][a['aircraft']]
    hits=(checks>=0)&(a['maint_class'][a['route']]==checks)
    satisfied=np.bincount(a['aircraft'][hits],weights=assign[hits],minlength=d['aircraft'])
    le(abs(ground+satisfied[required]-1))
    used=np.bincount(a['route'],weights=assign,minlength=d['rotations'])
    le(abs(z-used))
    flights=np.zeros(len(y))
    slots=np.zeros(a['capacity'].size)
    for bank in range(d['banks']):
        active=(a['duty_length']>bank) if 'duty_length' in a else np.ones(len(used),bool)
        np.add.at(flights,a['rotations'][active,bank],used[active])
        for arrival in (False,True):
            np.add.at(slots,slot(d,a,bank,arrival)[active],used[active])
    le(abs(flights+y-1))
    le(slots-a['capacity'].ravel())
    visits=a['bay']>=0
    le(np.bincount(a['bay'][visits],weights=used[visits])-1)
    return dict(passed=bool(worst<=1e-5),objective=float(a['cost']@assign+a['ground_price'][required]@ground+
                a['cancel_price'].ravel()@y),max_violation=worst)
