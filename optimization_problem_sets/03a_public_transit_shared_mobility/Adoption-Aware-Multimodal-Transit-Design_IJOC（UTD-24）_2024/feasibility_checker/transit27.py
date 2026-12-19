"""P0027 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    E,R=d['edges'],d['trips']
    z,f,x,g=(s[k] for k in ('open','path_open','chosen','cost'))
    if (tuple(map(len,(z,f,x,g)))!=(E,len(a['path_edges']),len(a['trip']),R) or
            any(not np.isfinite(v).all() for v in (z,f,x,g))):
        return dict(passed=False,objective=0.)
    worst=0.

    def le(v):
        nonlocal worst
        worst=max(worst,float(np.max(v,initial=0.)))

    for val in (z,f,x):
        le(-val)
        le(val-1)
        le(abs(val-np.rint(val)))
    le(abs(np.bincount(a['edge_from'],weights=z,minlength=d['hubs'])-
           np.bincount(a['edge_to'],weights=z,minlength=d['hubs'])))
    le(abs(z[a['fixed']]-1))
    isopen=np.append(z,1)[a['path_edges']].min(axis=1)
    le(abs(f-isopen))
    le(x-isopen[a['path']])
    k=a['trip']
    share=np.bincount(k,weights=x,minlength=R)
    le(share-1)
    # Independently accumulate generalized costs from the physical bus arcs.
    pe=a['path_edges']
    base=np.r_[a['edge_base'],0][pe].sum(axis=1)
    stops=np.r_[a['edge_stops'],0][pe].sum(axis=1)
    crowd=np.r_[a['edge_crowd'],0][pe].sum(axis=1)
    path=a['path']
    feeder=a['access'][k,a['feeders']//2]+a['egress'][k,a['feeders']%2]
    physical=(feeder+base[path]+stops[path]*a['stop_weight'][k]
              +crowd[path]*a['crowd_weight'][k])
    true_cost=(1-share)*a['direct']+np.bincount(k,weights=physical*x,minlength=R)
    le(abs(true_cost-g))
    cheapest=a['direct'].copy()
    available=isopen[path]>.5
    np.minimum.at(cheapest,k[available],physical[available])
    le(abs(cheapest[a['latent']]-true_cost[a['latent']]))
    adopted=a['latent'][k]&(feeder+base[path]+stops[path]<a['willingness'][k])
    obj=(a['opening']@z+a['passengers'][~a['latent']]@true_cost[~a['latent']]+
         (x[adopted]*a['passengers'][k[adopted]])@(physical[adopted]-d['fare']))
    return dict(passed=bool(worst<=1e-5),objective=float(obj),max_violation=worst)
