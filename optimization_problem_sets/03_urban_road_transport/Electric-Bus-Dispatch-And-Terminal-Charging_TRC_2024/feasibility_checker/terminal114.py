"""P0114 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    b,k,h,m=(d[key] for key in ('buses','routes','max_departures','charge_slots'));v=d['duration'];tol=1e-5
    bus,route,slot,serv,cb,ci=(np.asarray(s[q]) for q in ('bus','route','slot','service','charge_bus','charge_slot'))
    bad=dict(passed=False,objective=0.)
    if any(x.ndim!=1 or x.dtype.kind not in 'iu' for x in (bus,route,slot,serv,cb,ci)):return bad
    if not len(bus)==len(route)==len(slot)==len(serv) or len(cb)!=len(ci) or len(set(bus))!=len(bus):return bad
    if any(np.any((x<0)|(x>=ub)) for x,ub in ((bus,b),(route,k),(slot,h),(serv,2),(cb,b),(ci,m))):return bad
    n=np.bincount(route,minlength=k);q=np.bincount(route[serv==1],minlength=k);times=np.full(b,float(v))
    if len(set(zip(route,slot)))!=len(bus) or np.any(slot>=n[route]):return bad
    times[bus]=(slot+.5)*v/n[route]
    if np.any(times[bus]+tol<a['arrival'][bus]) or len(set(zip(cb,ci)))!=len(cb):return bad
    if np.any(np.bincount(ci,minlength=m)>d['chargers']) or np.any(ci*v/m-a['arrival'][cb]<1-tol) or np.any(times[cb]-(ci+1)*v/m<1-tol):return bad
    phi=np.asarray(s['phi']);gs=np.asarray(s['service_dev']);gd=np.asarray(s['deadhead_dev']);G=np.asarray(s['worst_deficit'])
    if phi.shape!=(b,) or gs.shape!=(k,) or gd.shape!=(k,) or G.shape!=(1,) or not all(np.isfinite(x).all() for x in (phi,gs,gd,G)):return bad
    charged=a['battery']+phi;need=np.where(serv,a['service_soc'][route],a['deadhead_soc'][route]);deficit=max([0.,*(100-charged[bus[serv==0]])])
    if np.any(phi< -tol) or np.any(charged>100+tol) or np.any(charged[bus]+tol<need) or np.any(phi>d['soc_per_slot']*np.bincount(cb,minlength=b)+tol):return bad
    if np.any(gs+tol<abs(q-a['target_service'])) or np.any(gd+tol<abs(n-q-a['target_deadhead'])) or G[0]+tol<deficit:return bad
    val=d['cost_service']*gs.sum()+d['cost_deadhead']*gd.sum()-d['reward_charge']*phi.sum()+d['cost_deficit']*G[0]
    return dict(passed=True,objective=float(val),service=int(q.sum()),deadhead=int((n-q).sum()),charged_soc=float(phi.sum()))
