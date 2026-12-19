"""P0034 registered large-instance feasibility checks."""

from fractions import Fraction as F
import numpy as np

def replay(d,a,x,src,theta):
    n=d['stations'];scale=65536
    if (x.shape!=(n,) or x.dtype!=bool or src.shape!=(n,) or src.dtype.kind not in 'iu' or
        np.any((src<0)|(src>=n)) or theta.shape!=(n,) or theta.dtype.kind!='i' or np.any(abs(theta)>100000)):
        raise ValueError('Invalid station, shipment or DC angle')
    sel=np.arange(n);flow=theta-theta[(sel+1)%n];net=flow-flow[(sel-1)%n]
    lo=np.zeros(n,'i8');hi=lo.copy();cost=F(0);dist=F(0);outside=F(0)
    deficit=0;checked=0;active=0;fallback=0
    weights=a['site_cost'].astype('i8')+a['shipping'][src,sel]+a['plant_cost'][src]+a['import_cost'][src]
    for i in range(n):
        if 'route_sites' in a:
            stops=a['route_sites'][i]
            valid=np.all((stops<0)|x[stops],axis=2)
            used=valid.any(axis=1)
            available=np.where(valid,a['route_length'][i].astype(np.int64),1000)
            pick=available.argmin(axis=1)
            rows=np.arange(len(pick))
            shortest=available[rows,pick]
            route,second=stops[rows,pick].T
            phi=np.r_[x[i],used&(8*shortest<=10*a['base'][i].astype('i4')+1)]
            unit_load=a['trip_weight'][i].astype('i8')*np.where(used,a['route_eta'][i,rows,pick],0)
            sums=np.bincount(route,weights=unit_load,minlength=n).astype('i8')
            both=second>=0
            sums+=np.bincount(second[both],weights=unit_load[both],minlength=n).astype('i8')
        else:
            first=a['first'][i];second=a['second'][i];default=a['base'][i].astype('i4')*3
            shortest=np.minimum(np.where(x[first],a['short'][i],default),np.where(x[second],a['long'][i],default))
            # lambda=shortest, pi=max(lambda-l,0), psi=0 for each distinct route.
            for site,length in ((first,a['short'][i]),(second,a['long'][i])):
                pi=np.maximum(0,shortest-length)
                if np.any(pi*x[site]) or np.any(shortest-pi>length) or np.any(pi>default.max()):
                    raise ValueError('Route dual infeasible')
            selected_first=shortest==a['short'][i];selected_second=shortest==a['long'][i]
            used=selected_first|selected_second;route=np.where(selected_first,first,second)
            if np.any(used&~x[route]):raise ValueError('Refuelling station closed')
            phi=np.r_[x[i],8*shortest<=10*a['base'][i].astype('i4')+1]
        mu=a['mu'][i].astype('i8');diag=a['diagonal'][i].astype('i8')
        mean=int(mu[phi].sum());v=bool(x[i] and mean>int(a['threshold'][i]))
        alpha=mean-int(a['threshold'][i]) if v else 0
        var=int(n*diag[phi].sum()+int(a['factor'][i,phi].sum())**2)
        beta=var+alpha**2;q=F(alpha**2,beta) if beta else F(0)
        if q>int(x[i]) or beta*q!=alpha**2 or (1-q)*beta!=var:raise ValueError('Original service cones')
        if 'route_sites' not in a:
            unit_load=a['trip_weight'][i].astype('i8')*np.where(selected_first,a['eta_first'][i],np.where(selected_second,a['eta_second'][i],0))
            sums=np.bincount(route,weights=unit_load,minlength=n).astype('i8')
        lo+=sums*((scale*q).__floor__());hi+=sums*((scale*q).__ceil__())
        cost+=q*int(sums@weights)
        dist+=q*int((shortest*used)@a['trip_weight'][i].astype('i8'))
        base=int(a['base'][i].astype('i8')@a['trip_weight'][i]);outside+=(1-q)*base
        # Universal service upper for any possible binary coverage vector.
        M=int(mu.sum());H=sum(int(k)**2*(12//int(g)) for k,g in zip(mu,diag))
        H=F(H,12*n)*F(M-int(a['threshold'][i]),M)**2
        deficit+=base*(scale/(1+H)).__floor__()
        active+=int(q>0);fallback+=int((~used).sum());checked+=len(route)
    if (5*dist<outside or np.any(hi>scale*a['site_capacity'].astype('i8')*x)):raise ValueError('Coverage or station capacity')
    pc_lo=np.zeros(n,'i8');np.add.at(pc_lo,src,lo)
    available=pc_lo+scale*net
    if np.any(available<0):raise ValueError('Power generation negative')
    green=np.minimum(a['renew_cap'],available//scale)
    cost+=int(flow.__abs__()@a['line_cost'])+int(net@a['import_cost'])
    cost-=int(green@(a['import_cost'].astype('i8')-a['renew_cost']))
    cost_unit=sum(int(a[k].min()) for k in ('plant_cost','site_cost','shipping'))+min(int(a['import_cost'].min()),int(a['renew_cost'].min()))
    lower=cost_unit*(deficit//(5*int(a.get('route_length',a['long']).max())))
    upper=(scale*cost).__ceil__()
    if not (0<=lower<=cost*scale<=upper):raise ValueError('Bounds crossed')
    return dict(passed=True,lower_ticks=lower,upper_ticks=upper,lower_bound=lower/scale,upper_bound=upper/scale,
                objective=float(cost),exact_objective_hex=[hex(cost.numerator),hex(cost.denominator)],
                global_optimum_proved=lower==upper,arcs=n*n,trip_count=checked,real_route_station_conditions=2*checked,
                open_stations=int(x.sum()),active_origins=active,unserved_trips=fallback,
                transferring_lines=int(np.count_nonzero(flow)),renewable_power=int(green.sum()))
