"""P0204 registered large-instance feasibility checks."""

import numpy as np

def voyage(a):
    w=a["distance"]
    lo=w/a["vmax"];hi=w/a["vmin"];origin=a["ETA"]-(w/a["v0"]).sum(axis=1)
    K=a["fuel_price"]*a["main"]*(w/a["design"])**3
    D=a["fuel_price"]*a["aux"]-a["port"][:,None]
    return lo,hi,origin,K,D

def verify(d,a,sol):
    n,H,B,Q=[d[z] for z in ("ships","hours","berths","cranes")]
    keys=("cranes","berth","start","end","voyage_hours","multiplier","shore_hours")
    # Binary shore use can be submitted as bool. Normalise numeric types
    # before signed arithmetic so that bool negation and integer wraparound
    # cannot change the feasibility test.
    if any(z not in sol or np.asarray(sol[z]).dtype.kind not in 'biuf' for z in keys):
        return dict(passed=False,objective=0.)
    cr,b,s,end,tau,lam,power=(np.asarray(sol[z],dtype=np.float64) for z in keys)
    if any(v.shape!=sh or not np.isfinite(v).all() for v,sh in zip((cr,b,s,end,tau,lam,power),((n,H),(n,),(n,),(n,),(n,2),(n,),(n,H)))):
        return dict(passed=False,objective=0.)
    if np.any(b<0) or np.any(b>=B) or np.any(b!=np.rint(b)) or np.any(cr!=np.rint(cr)):
        return dict(passed=False,objective=0.)
    b=b.astype(int);lo,hi,org,K,D=voyage(a);arrival=org+tau.sum(axis=1);hours=np.arange(H);error=0.
    def le(val,tol=0):
        nonlocal error
        error=max(error,float(np.max(np.asarray(val)-tol,initial=0)))
    le(-s);le(end,H);le(s,end);le(a["length"],a["berth_length"][b])
    le(abs(cr.sum(axis=1)-a["work"]));le(cr.sum(axis=0),Q);on=cr!=0
    le(a["qmin"][:,None]*on,cr);le(cr,a["qmax"][:,None])
    for q in np.unique(cr):
        if q>0:le((cr==q).sum(axis=0),1)
    le(s+on.sum(axis=1),end);le((hours+1)*on,end[:,None]);le(s[:,None],hours*on+H*(~on))
    for which in range(B):
        indices=np.flatnonzero(b==which);sort=indices[np.argsort(s[indices])]
        le(end[sort[:-1]],s[sort[1:]]);le(len(sort),H)
    le(lo,tau);le(tau,hi);le(-arrival);le(arrival,s)
    # KKT stationarity over segment bounds; nonzero signed total-time
    # multiplier must bind the relevant arrival boundary.
    grad=-2*K/tau**3+D+lam[:,None]
    le(np.where(tau>lo+2e-7,grad,0));le(np.where(tau<hi-2e-7,-grad,0))
    le(np.where(lam>1e-6,s-arrival,0))
    le(np.where(lam< -1e-6,arrival,0))
    le(abs(power-np.rint(power)));le(-power);le(power,1);cnt=power.sum(axis=1)
    eligible=((hours>=s[:,None])&(hours<end[:,None])&a["shore"][:,None].astype(bool)&a["shore_berth"][b,None].astype(bool))
    le(power,eligible);le(cnt,end-s)
    ad=a["tariff"]*a["power"][:,None]-a["port"][:,None]
    actual=(power*ad).sum(axis=1)+a["fee"]*np.where(cnt>=d["threshold"],d["rebate"],1.)
    for i in range(n):
        add=np.sort(ad[i,eligible[i]])[:max(0,int(np.floor(end[i]-s[i]+1e-9)))]
        ids=np.arange(len(add)+1)
        candidate=np.r_[0,np.cumsum(add)]+a["fee"][i]*np.where(ids>=d["threshold"],d["rebate"],1.)
        le(abs(actual[i]-candidate.min()))
    delays=np.maximum(end-a["due"],0)*a["weight"]
    obj=float(delays@(1+2*a["shore"]+a["scrubber"]))
    sailing=(K/tau**2+a["fuel_price"]*a["aux"]*tau).sum(axis=1)
    cost=sailing+a["port"]*(end-arrival)+actual
    return dict(passed=bool(error<=2e-5),objective=obj,maximum_violation=error,ship_cost_total=float(cost.sum()),
                upper_objectives=[float(delays@a["shore"]),float(delays@a["scrubber"]),float(delays.sum())],
                carrier_costs=np.bincount(a["carrier"],weights=cost).tolist(),
                lower_level_proof="Convex per-segment KKT and exhaustive cheapest distinct hour subsets by cardinality.",
                vessels=n,shore_hours=int(np.rint(cnt.sum())))
