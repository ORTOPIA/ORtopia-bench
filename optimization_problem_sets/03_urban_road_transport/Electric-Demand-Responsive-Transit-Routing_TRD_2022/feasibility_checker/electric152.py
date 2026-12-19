"""P0152 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    tol=3e-5
    seen=set();cost=0.;ok=True;p=len(a['dest']);theta=d['charge_rate']
    for k,menu in enumerate(s['routes']):
        port=p+a['home'][k];deficit=0.;ready=0.;previous_active=True
        count=0
        for i,route in enumerate(menu):
            valid=route[route>=0]
            start=s['start'][k,i];c=s['charge'][k,i]
            if not np.isfinite(start+c) or start<ready-tol or c<-tol:
                return dict(passed=False,objective=0.)
            if i and start>ready+tol and deficit>theta+tol:ok=False
            if not len(valid):
                if abs(c)>tol:ok=False
                previous_active=False;ready=start
                continue
            if not previous_active or any(x in seen or x>=p for x in valid) or len(set(valid))!=len(valid):
                return dict(passed=False,objective=0.)
            end=p+a['dest'][valid[0]]
            if any(p+a['dest'][x]!=end for x in valid):ok=False
            load=0;now=start;energy=0.;count+=1
            for nxt in [*valid,end]:
                t=a['travel'][port,nxt];now+=t
                energy+=t*(d['empty_energy']+d['load_energy']*load)
                cost+=d['travel_cost']*t;port=nxt
                if nxt<p:
                    load+=a['party'][nxt]
                    cost+=d['deviation_cost']*a['party'][nxt]*abs(now-a['due'][nxt]);seen.add(nxt)
            deficit+=energy
            ok &= bool(load<=d['capacity'] and now<=d['horizon']+tol and deficit<=d['battery']+tol)
            deficit-=theta*c;ready=now+c
            ok &= deficit>=-tol
            cost+=d['trip_cost']+d['charge_cost']*c
        if count:cost+=d['vehicle_cost']
    return dict(passed=bool(ok and len(seen)==p),objective=float(cost))
