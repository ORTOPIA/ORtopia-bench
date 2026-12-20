"""P0011 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,sol):
    """Reconstruct every depot route and replay clocks, loads, battery and FIFO order."""
    try:
        n=d['requests'];last=len(a['site'])-1;N=last+1;B=d['battery'];Q=d['load_capacity'];H=d['horizon']
        src=np.asarray(sol['src']);dst=np.asarray(sol['dst'])
        if src.shape!=dst.shape or src.ndim!=1 or src.dtype.kind not in 'iu' or dst.dtype.kind not in 'iu':
            raise ValueError('Invalid saved arcs')
        arcs=list(zip(src.tolist(),dst.tolist()))
        if len(set(arcs))!=len(arcs) or any(not (0<=u<last and 0<v<=last and u!=v) for u,v in arcs):
            raise ValueError('Duplicate or invalid arc')
        route_starts=[v for u,v in arcs if u==0];succ={u:v for u,v in arcs if u>0}
        if not 1<=len(route_starts)<=d['vehicles'] or len(succ)!=sum(u>0 for u in src):
            raise ValueError('Degree or fleet violation')
        times=np.array([sol[k] for k in ('arr','start','leave','incoming_energy','available_energy','incoming_load','depart_load','route','visit')])
        if times.shape != (9, N) or times.dtype.kind not in 'iuf' or not np.isfinite(times).all():
            raise ValueError('Invalid vehicle state')
        times = times.astype(np.float64, copy=False)
        # Placeholders at the depots and unused charging nodes still have physical domains.
        upper = np.array([H, H, H, B, B, Q, Q, last, 1], dtype=float)[:, None]
        if (np.any(times < -2e-5) or np.any(times > upper + 2e-5)
                or np.any(np.abs(times[7:] - np.rint(times[7:])) > 2e-5)):
            raise ValueError('Invalid vehicle state domain')
        arr,start,leave,e0,e1,load0,load1,tag,visit=times
        xy=a['site_xy'][a['site']];seen={};violation=0.;travel=0;wait=0.;chargings=0
        def check(value):
            nonlocal violation
            violation=max(violation,float(value))
        for first in route_starts:
            u=0;v=first;time=0.;energy=B;load=0
            while True:
                distance=int(np.ceil(10*np.hypot(*(xy[v]-xy[u]))));travel+=distance;time+=distance;energy-=distance
                check(-energy)
                if v==last:
                    check(time-H);check(abs(load));break
                if v in seen or v not in succ:raise ValueError('Cycle, shared visit or truncated route')
                seen[v]=first
                check(abs(visit[v]-1));check(abs(tag[v]-first));check(abs(e0[v]-energy));check(abs(load0[v]-load))
                check(abs(arr[v]-time));check(time-start[v]);check(a['early'][v]-start[v]);check(start[v]-a['late'][v]);wait+=start[v]-time
                if v>2*n:
                    duration=(B-energy)*d['charge_time_per_unit'];energy=B;chargings+=1
                else:
                    if v>n and (v-n not in seen or seen[v-n]!=first):raise ValueError('Delivery before pickup on this route')
                    duration=a['service'][v];load+=int(a['change'][v])
                time=start[v]+duration
                check(-load);check(load-Q);check(abs(leave[v]-time));check(abs(load1[v]-load));check(abs(e1[v]-energy))
                u,v=v,succ[v]
        if set(succ)!=set(seen) or any(z not in seen for z in range(1,2*n+1)):raise ValueError('Missing compulsory operation')
        for v in range(2*n+1,last):
            if v not in seen:check(abs(visit[v]));check(abs(arr[v]));check(abs(start[v]))
        for site in set(a['site'][list(seen)]):
            seq=sorted((v for v in seen if a['site'][v]==site),key=lambda v:(start[v],arr[v],v))
            for u,v in zip(seq,seq[1:]):
                check(leave[u]-start[v]);check(arr[u]-arr[v])
        return dict(passed=violation<=2e-5,objective=float(d['distance_weight']*travel+d['waiting_weight']*wait),
                    maximum_violation=violation,vehicle_routes=len(route_starts),charging_visits=chargings,
                    distance=travel,total_wait=float(wait),replayed_mandatory_operations=2*n)
    except (ValueError,KeyError,TypeError,IndexError,OverflowError):
        return dict(passed=False,objective=0.)
