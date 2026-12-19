"""P0028 registered large-instance feasibility checks."""

import numpy as np

def market(d,a):
    paths=a['paths'][a['origin'],a['destination']]
    wait=np.where(a['mode'][:,None]==0,0.,d['period']/(2*a['grids']))
    base=a['travel'][paths].sum(axis=2)+a['transfer_time'][a['origin'],a['destination']]
    unreliable=a['unreliable'][paths].sum(axis=2)
    tariff=a['tariff'][paths].sum(axis=2)+a['transfer_tariff'][a['origin'],a['destination']]
    reservation=np.where(a['competing'],np.minimum(a['outside'],a['competitor']),a['outside'])
    # Positive carrier flow requires both on-time delivery and a nonnegative
    # price at the cheapest competing/outside generalized cost.
    maxwait=np.minimum(a['deadline'][:,None]-base,
        (reservation[:,None]-a['vor'][:,None]*unreliable)/a['vot'][:,None]-base)
    low=wait.min(axis=1)[paths].sum(axis=2)
    high=wait.max(axis=1)[paths].sum(axis=2)
    k,l=(z.astype(np.int32) for z in np.nonzero(low<=maxwait))
    arcs=paths[k,l]
    ceilings=maxwait[k,l]
    upper=high[k,l]
    uncertain=np.flatnonzero(ceilings<upper).astype(np.int32)
    profit=reservation[k]-a['vot'][k]*base[k,l]-a['vor'][k]*unreliable[k,l]-tariff[k,l]
    return k,l,arcs,uncertain,ceilings,upper,profit,wait

def verify(d,data,s):
    a=dict(data) if hasattr(data,'files') else data
    k,l,path,gate,limit,upper,profit,wait=market(d,a)
    G=s['choice']
    flow=s['flow']
    f=s['active']
    h=s['weighted_load']
    service=np.flatnonzero(a['mode']!=0)
    if (G.shape!=a['grids'].shape or flow.shape!=k.shape or f.shape!=gate.shape
            or h.shape!=(len(service),G.shape[1]) or not all(np.isfinite(v).all() for v in (G,flow,f,h))):
        return dict(passed=False,objective=0.)
    violation=0.

    def le(val):
        nonlocal violation
        violation=max(violation,float(np.max(val,initial=0.)))

    for binary in (G,f):
        le(-binary)
        le(binary-1)
        le(abs(binary-np.rint(binary)))
    le(abs(G.sum(axis=1)-1))
    y=(G*a['grids']).sum(axis=1)
    actualwait=(wait*G).sum(axis=1)
    pwait=actualwait[path].sum(axis=1)
    le(-flow)
    le(flow-a['q'][k])
    le(flow[gate]-a['q'][k[gate]]*f)
    le(pwait[gate]-limit[gate]-(upper[gate]-limit[gate])*(1-f))
    units=np.bincount(k,weights=flow,minlength=d['orders'])
    le(units-a['q'])
    # Reconstruct a price, outside/competitor allocation, and realized cash
    # margin directly from the original shipper-choice model.
    reservation=np.where(a['competing'],np.minimum(a['outside'],a['competitor']),a['outside'])
    time=a['travel'][path].sum(axis=1)+a['transfer_time'][a['origin'][k],a['destination'][k],l]+pwait
    general=a['vot'][k]*time+a['vor'][k]*a['unreliable'][path].sum(axis=1)
    charge=reservation[k]-general
    used=flow>1e-7
    le(-charge[used])
    le(time[used]-a['deadline'][k[used]])
    tariff=a['tariff'][path].sum(axis=1)+a['transfer_tariff'][a['origin'][k],a['destination'][k],l]
    loads=np.zeros(len(y))
    wt=np.zeros(len(y))
    for edge in path.T:
        loads+=np.bincount(edge,weights=flow,minlength=len(y))
        wt+=np.bincount(edge,weights=flow*(a['vot'][k]+d['waiting_charge']),minlength=len(y))
    le(loads-a['capacity']*y)
    le(abs(h-wt[service,None]*G[service]))
    cash=float(np.dot(flow,charge-tariff-d['waiting_charge']*pwait)-a['fixed']@y
               -d['idle_charge']*np.sum(a['capacity']*y-loads))
    return dict(passed=bool(violation<=1e-5),objective=cash,max_violation=violation)
