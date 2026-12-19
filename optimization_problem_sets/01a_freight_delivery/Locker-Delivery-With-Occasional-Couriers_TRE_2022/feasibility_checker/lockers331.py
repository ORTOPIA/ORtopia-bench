"""P0331 registered large-instance feasibility checks."""

import numpy as np

def road_cost(xy,factor,axis):
    i,j=(x.astype(np.int32) for x in np.nonzero(~np.eye(len(xy),dtype=bool)))
    delta=xy[j]-xy[i]
    c=factor*(np.linalg.norm(delta,axis=1)+np.abs(delta)@axis)
    return i,j,c

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,L,h=d['customers'],d['lockers'],d['couriers']
    mode,src,dst,link=(s[key] for key in ('mode','left','right','courier_link'))
    opened,stock,arc,y=(s[key] for key in ('supplied','stock','supply_arc','supply_cargo'))
    I,J,price=road_cost(a['sites'],a['supply_scale'][0],a['supply_axis'])
    if (not len(mode)==len(src)==len(dst) or any(z.ndim!=1 or not np.issubdtype(z.dtype,np.integer) for z in (mode,src,dst,link))
            or any(np.any((z<0)|(z>n)) for z in (src,dst)) or np.any(src==dst) or np.any((mode<0)|(mode>L))
            or np.any((link<0)|(link>=len(a['fee']))) or tuple(map(len,(opened,stock,arc,y)))!=(L,L,len(I),len(I))
            or any(not np.isfinite(z).all() for z in (opened,stock,arc,y,s['integer_error']))):
        return dict(passed=False,objective=0.)
    assigned=a['customer'][link]
    courier=a['courier'][link]
    visits=np.bincount(assigned,minlength=n)
    loads=np.bincount(a['origin'],weights=a['own'],minlength=L+1)
    loads+=np.bincount(a['origin'][courier],weights=a['demand'][assigned],minlength=L+1)
    fee=float(a['fee'][link].sum()+arc@price)
    peak=max(float(max(s['integer_error'])),float(np.max(np.bincount(courier,minlength=h)-1,initial=0.)))
    for v in range(L+1):
        which=mode==v
        i,j=src[which],dst[which]
        # Multiple routes per site are allowed, with one visit per selected house.
        successor=dict(zip(i[i>0].tolist(),j[i>0].tolist()))
        if len(successor)!=np.count_nonzero(i):
            return dict(passed=False,objective=0.,reason='duplicate road departure')
        xy=np.vstack((a['sites'][v],a['homes']))
        delta=xy[j]-xy[i]
        fee+=float((np.linalg.norm(delta,axis=1)+np.abs(delta)@a['road_axis'][v]).sum()*a['cost_scale'][v])
        for start in j[i==0]:
            cur=int(start)
            load=0.
            while cur:
                if cur not in successor:
                    return dict(passed=False,objective=0.,reason='repeated or open professional tour')
                visits[cur-1]+=1
                load+=a['demand'][cur-1]
                cur=successor.pop(cur)
            peak=max(peak,load-a['limit'][v])
            loads[v]+=load
        if successor:
            return dict(passed=False,objective=0.,reason='non-depot professional component')
    if not np.all(visits==1):
        return dict(passed=False,objective=0.,reason='customer coverage')
    def bound(z):
        return float(np.max(z,initial=0.))
    for z in (arc,opened):
        peak=max(peak,bound(-z),bound(z-1),bound(abs(z-np.rint(z))))
    peak=max(peak,bound(abs(stock-loads[1:])),bound(stock-opened*a['room']),bound(-y),
             bound(y-arc*d['supply_capacity']),bound(abs(y[J==0])))
    for endpoints in (I,J):
        degree=np.bincount(endpoints,weights=arc,minlength=L+1)
        peak=max(peak,bound(abs(degree[1:]-opened)))
    incoming=np.bincount(J,weights=y,minlength=L+1)
    outgoing=np.bincount(I,weights=y,minlength=L+1)
    peak=max(peak,bound(abs((incoming-outgoing)[1:]-stock)))
    return dict(passed=bool(peak<=1e-5),objective=fee,max_violation=peak)
