"""Exact two-zone P2 with continuous Y and the author's positive roots of (16)."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from intensity_roots import ensure_positive_root


@lru_cache(maxsize=4096)
def mixtures(capacity,occupancy,waiting,reliability):
    """(lower, upper, lower-end prefix, upper-end prefix, upper-end weight)."""
    assert 1<=occupancy<=capacity
    bounds={i:root(i,waiting,reliability) for i in range(1,capacity+1)}
    results=[]
    for low in range(1,occupancy+1):
        for high in range(occupancy,capacity+1):
            if low==high:
                weight=F(0)
            else:
                weight=F(occupancy-low,high-low)
            a=(1-weight)*bounds[low][0]+weight*bounds[high][0]
            b=(1-weight)*bounds[low][1]+weight*bounds[high][1]
            results.append((a,b,low,high,weight))
    return results


root=lru_cache(maxsize=512)(ensure_positive_root)


def best_relocation(arrival,service,idle,capacities,zone_time,flow_cost,theta,
                    reliability="1/2",waiting=0,minimum_w=0):
    """Return the exact optimum on this event (or an exhausted-domain certificate).

    All time and rate data may be rationals/strings. minimum_w=0 permits
    zero interzone/diagonal flows; minimum_w=1 uses strictly positive Z+.
    The four X choices and every reachable final integer split are checked.
    """
    rates=list(map(F,arrival));mu=list(map(F,service));theta=F(theta)
    idle=list(idle);capacities=list(capacities)
    assert len(idle)==len(capacities)==len(mu)==len(rates)==2
    assert all(isinstance(i,int) and i>=0 for i in idle+capacities)
    assert min(rates+mu+[theta])>=0 and minimum_w in (0,1)
    times=[[F(v) for v in row] for row in zone_time]
    r=[[F(v) for v in row] for row in flow_cost]
    assert min(v for row in r for v in row)>=0
    winner=None;stats={"reachable_splits":0,"assignments_considered":0,"feasible_assignments":0,"precision_indeterminate":0}
    B=sum(idle);q=minimum_w
    for n0 in range(max(0,B-capacities[1]),min(capacities[0],B)+1):
        z=[n0,B-n0]
        # Minimal flow for a given split: mandatory base plus net transfer.
        w=[[q,q+max(0,idle[0]-n0)],[q+max(0,n0-idle[0]),q]]
        if any(sum(w[j])>idle[j] for j in range(2)):continue
        assert [idle[j]-sum(w[j])+w[0][j]+w[1][j] for j in range(2)]==z
        stats["reachable_splits"]+=1
        move=theta*sum(r[i][j]*w[i][j] for i in range(2) for j in range(2))
        for assign in product(range(2),repeat=2):
            stats["assignments_considered"]+=1
            mixes=[];bounds=[]
            for j in range(2):
                if j not in assign:
                    # An integer prefix establishes (6) at zero assigned load.
                    mixes.append((z[j],z[j],F(0)))
                    bounds.append(F(0))
                    continue
                if z[j]==0:break
                load=sum((rates[i] for i in range(2) if assign[i]==j),F(0))
                candidates=mixtures(capacities[j],z[j],int(waiting),F(reliability))
                best=max(candidates,key=lambda row:row[0])
                if load>mu[j]*best[0]:
                    if load<=mu[j]*max(c[1] for c in candidates):
                        stats["precision_indeterminate"]+=1
                    break
                mixes.append(best[2:]);bounds.append(mu[j]*best[0]-load)
            if len(mixes)!=2:continue
            obj=move+sum(rates[i]*times[i][assign[i]] for i in range(2))
            stats["feasible_assignments"]+=1
            if winner is not None and obj>=winner[0]:continue
            ys=[]
            for limit,(low,high,p) in zip(capacities,mixes):
                ys.append([str(F(int(m<=low))*(1-p)+int(m<=high)*p) for m in range(1,limit+1)])
            assert [sum(map(F,row)) for row in ys]==z
            x=[[int(t==j) for j in range(2)] for t in assign]
            winner=(obj,dict(X=x,Y=ys,W=w,D=[sum(col) for col in zip(*w)],S=list(map(sum,w)),
                             resulting_units=z,queue_capacity_surplus_at_least=list(map(str,bounds))))
    if stats["precision_indeterminate"]:
        raise ArithmeticError("Exact queue comparison needs narrower isolating intervals")
    return dict(status="proven_optimal" if winner else "proven_infeasible",objective=str(winner[0]) if winner else None,
                optimum=winner[1] if winner else None,minimum_W=minimum_w,coverage=stats)


def reserved_units(d):
    # Each descriptor represents distinct available vehicles at the specified
    # home, with lexicographically later IDs than the explicitly listed cars.
    groups=d.get('parked_fleet')
    if groups is None:return [0,0]
    if not isinstance(groups,list) or len(groups)!=2:raise ValueError('Invalid parked fleet')
    counts=[]
    for z,item in enumerate(groups):
        prefix='zz_reserved_'+str(z)+'_'
        if (set(item)!={'id_prefix','count','location'} or item['id_prefix']!=prefix
                or item['location']!=d['graph']['home'][z] or type(item['count']) is not int or item['count']<1
                or any(v['id']>=prefix for v in d['fleet'])):raise ValueError('Invalid physical fleet ID or home')
        counts.append(item['count'])
    return counts

def parked_representatives(d,vehicles):
    """Every parked dispatch candidate ties an earlier physical idle car."""
    if 'parked_fleet' not in d:return
    reserved_units(d)
    for home in d['graph']['home']:
        location=F(d['graph']['nodes'][home]['xy'][0])
        if not any(F(v['x'])==location and not v['aboard'] and not v['jobs'] and not v['route']
                   and v['relocating'] is None for v in vehicles.values()):
            raise ValueError('A parked fleet needs another explicit dispatch representative')

def fleet_optimum(idle,caps,times,cost,theta,rates,mu,reliability,waiting,q):
    import math
    eta=F(reliability)
    if waiting!=0 or not 0<eta<1 or any(rate<0 for rate in rates) or min(mu)<=0:
        raise ValueError('Unsupported queue inputs')
    if min(x for r in times for x in r)<0 or any(times[i][i]!=0 for i in (0,1)) or min(x for row in cost for x in row)<0 or F(theta)<0:
        raise ValueError('No valid self-assignment lower bound')
    for j,count in enumerate(idle):
        if not 2*q<=count<=caps[j] or count<1:raise ValueError('Unavailable vehicle at the requested position')
        # At b=0 the m-1 term in (16) is m/x^2. This proves
        # rho_m >= floor(sqrt((1-eta)m)) without computing a factorial.
        x=math.isqrt(int((1-eta)*count))
        if rates[j]>mu[j]*x:raise ValueError('Prefix failed its certified original queue inequality')
    objective=F(theta)*q*sum(map(sum,cost))
    runs=[[{'length':count,'value':'1'},{'length':cap-count,'value':'0'}] for count,cap in zip(idle,caps)]
    return dict(status='proven_optimal',objective=str(objective),minimum_W=q,
        optimum=dict(X=[[1,0],[0,1]],Y=[{'runs':[r for r in row if r['length']]} for row in runs],
            W=[[q,q],[q,q]],D=[2*q]*2,S=[2*q]*2,resulting_units=idle),
        certificate='Identity assignments attain the nonnegative travel lower bound; every W equals the original integer-domain floor.')


