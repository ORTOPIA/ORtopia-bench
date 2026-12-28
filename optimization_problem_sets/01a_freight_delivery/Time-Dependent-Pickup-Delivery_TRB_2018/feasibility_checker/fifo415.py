"""P0415 registered large-instance feasibility checks."""

import numpy as np

def integral(a,t):
    br=a['breaks'];v=a['speed']
    idx=np.clip(np.searchsorted(br,t,side='right')-1,0,len(v)-1)
    return np.r_[0,np.cumsum(np.diff(br)*v)][idx]+(t-br[idx])*v[idx]

def inverse(a,val):
    br=a['breaks'];v=a['speed'];meter=np.r_[0,np.cumsum(np.diff(br)*v)]
    idx=np.clip(np.searchsorted(meter,val,side='right')-1,0,len(v)-1)
    return br[idx]+(val-meter[idx])/v[idx]

def verify(d,stored,s):
    a=dict(stored) if hasattr(stored,'files') else stored
    r=d['requests'];n=2*r;Q=d['capacity'];H=d['horizon'];q=np.r_[a['demand'],-a['demand']]
    i,j,starts,ends,inc,clk,load,ret=(s[k] for k in ('tail','head','starts','ends','accepted','clock','loads','returns'))
    if (len(i)!=len(j) or clk.shape!=(n,) or load.shape!=(n,) or ret.shape!=(r,)
            or not all(np.isfinite(v).all() for v in s.values()) or len(starts)!=len(ends)
            or len(starts)>d['vehicles'] or any(not np.issubdtype(v.dtype,np.integer) for v in (i,j,starts,ends,inc))
            or any(np.any((v<l)|(v>=h)) or len(np.unique(v))!=len(v) for v,l,h in ((i,0,n),(j,0,n),(starts,0,r),(ends,r,n),(inc,0,r)))):
        return dict(passed=False, objective=0., reason='Invalid dimensions, nonfinite values, vehicle count or node indices')
    seen=set();served=set();last=set();links=dict(zip(i,j));peak=float(max(s['integer_error']))
    failure='integer decision residual'
    def excess(label, value):
        nonlocal peak, failure
        current=float(np.max(value, initial=0.))
        if current>peak:
            peak=current
            failure=label
    ends=set(map(int,ends));excess('nonnegative return time', -ret);excess('return horizon', ret-H)
    for u in starts:
        prev=a['depot'];leave=0.;amount=0;onboard=set()
        while True:
            u=int(u)
            if u in seen:return dict(passed=False, objective=0., reason='Repeated route node')
            seen.add(u);loc=a['xy'][u]
            dist=16*np.linalg.norm(loc-prev)
            required=inverse(a,integral(a,leave)+dist)
            excess('travel time', required-clk[u]);excess('earliest service', a['lower'][u]-clk[u]);excess('latest service', clk[u]-a['upper'][u])
            amount+=q[u];excess('negative load', -amount);excess('vehicle capacity', amount-Q);excess('reported load', abs(load[u]-amount))
            if u<r:
                served.add(u);onboard.add(u)
            elif u-r in onboard:
                onboard.remove(u-r)
            else:return dict(passed=False,objective=0.,reason='delivery has no pickup on same route')
            prev=loc;leave=clk[u]+a['service'][u]
            if u in ends:
                if onboard or u in links:return dict(passed=False, objective=0., reason='Terminal service has remaining load or successor')
                required=inverse(a,integral(a,leave)+16*np.linalg.norm(prev-a['depot']))
                excess('depot return time', required-ret[u-r]);last.add(u);break
            if u not in links:return dict(passed=False, objective=0., reason='Route ends without a terminal service')
            u=links.pop(u)
    if links or served!=set(inc) or last!=ends:return dict(passed=False, objective=0., reason='Unvisited arcs, accepted requests or terminal set differ from routes')
    unused=np.ones(r,dtype=bool);unused[[e-r for e in ends]]=False;excess('unused return time', abs(ret[unused]))
    value=a['profit'][inc].sum()-d['vehicle_cost']*len(starts)-d['time_cost']*ret.sum()
    return dict(passed=bool(peak<1e-5),max_violation=peak,
                reason=None if peak<1e-5 else f"{failure}: residual {peak:.12g}, tolerance 1e-5",objective=float(value))
