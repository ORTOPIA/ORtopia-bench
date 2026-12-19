"""Exact chronological vehicle scheduling with per-visit reloads and soft service windows."""
from functools import lru_cache
from fractions import Fraction

import numpy as np


def solve(case, derived, service, demand, windows, distance):
    sites = derived['I']
    n = len(sites)
    assert sites==list(range(1,n+1)) and all(derived['U_i'][i]==[1] for i in sites)
    speed = case['travel_speed']
    w1,w2,w3 = case['weights']
    cap = case['capacity']
    assert isinstance(speed,int) and speed>0 and min(w1,w2,w3)>0
    casts = lambda vals: [int(a) for a in vals]
    assert all(int(v)==v for i in range(n+1) for v in distance[i])
    assert all(int(s)==s and int(q)==q and 0<q<=cap and s>0 for s,q in zip(service[1:],demand[1:]))
    drive = [casts(row) for row in distance]
    dt = [0]+[int(s*speed) for s in service[1:]]
    qty = [0]+casts(demand[1:])
    low,high = [0],[0]
    for i in sites:
        a,b = windows[i]
        assert a*speed==int(a*speed) and b*speed==int(b*speed)
        low.append(int(a*speed))
        high.append(int(b*speed))
    # For any fixed route, all service-time variables have a difference-constraint
    # chain with integral right sides in these time units. Partition by the sides
    # of each integral window. Each region is integral and the penalty is linear,
    # so a minimizing continuous schedule has an integral representative.
    # Waiting past the last upper window can only increase future penalties.
    horizon=max(high)+sum(dt)+2*n*max(max(row) for row in drive)
    t=np.arange(horizon+1,dtype=np.int64)
    bad=np.int64(2**58)
    delay = [w3*(np.maximum(0,a-t)+np.maximum(0,t-b)) for a,b in zip(low,high)]
    # Monetary units are 1/speed. Travel distances themselves keep original units.
    fare = [[w2*speed*drive[i][j]*case['unit_travel_cost'][str(i)][str(j)]
             for j in range(n+1)] for i in range(n+1)]
    maximum_fare=max(max(row) for row in fare)
    maximum_fixed=max(case['fixed_cost'].values())*w1*speed
    assert all(0<=v for row in fare for v in row) and min(case['fixed_cost'].values())>=0
    assert n*(2*maximum_fare+w3*horizon+maximum_fixed)<bad//4
    masks=1<<n
    fronts=[{} for _ in range(masks)]
    finish={}
    for i in sites:
        f=np.full(len(t),bad,dtype=np.int64)
        start=drive[0][i]
        f[start:]=fare[0][i]+delay[i][start:]
        fronts[1<<(i-1)][i,qty[i]]=f
    transitions=0

    def edges(last,load,k):
        if load+qty[k]<=cap:
            yield False,load+qty[k],drive[last][k],fare[last][k]
        yield True,qty[k],drive[last][0]+drive[0][k],fare[last][0]+fare[0][k]

    for mask in range(1,masks):
        best=None
        for (j,load),cost in fronts[mask].items():
            end=int(np.argmin(cost))
            candidate=(int(cost[end])+fare[j][0],j,load,end)
            if best is None or candidate<best:
                best=candidate
            available=np.minimum.accumulate(cost)
            for k in sites:
                bit=1<<(k-1)
                if mask&bit:
                    continue
                for _,newload,travel,arc in edges(j,load,k):
                    earliest=dt[j]+travel
                    target=fronts[mask|bit]
                    state=(k,newload)
                    if state not in target:
                        target[state]=np.full(len(t),bad,dtype=np.int64)
                    updated=available[:len(t)-earliest]+arc+delay[k][earliest:]
                    np.minimum(target[state][earliest:],updated,out=target[state][earliest:])
                    transitions+=1
        if best is not None and best[0]<bad:
            finish[mask]=best
    def backtrack(mask):
        value,j,load,clock=finish[mask]
        visits=[]
        while mask:
            p=fronts[mask][j,load][clock]
            before=mask^(1<<(j-1))
            if not before:
                assert p==fare[0][j]+delay[j][clock] and clock>=drive[0][j]
                visits.append((j,clock,False))
                break
            options=[]
            for (i,oldload),cost in fronts[before].items():
                for reload,newload,travel,arc in edges(i,oldload,j):
                    until=clock-travel-dt[i]
                    if newload!=load or until<0:
                        continue
                    prev=int(np.argmin(cost[:until+1]))
                    if int(cost[prev])+arc+delay[j][clock]==p:
                        options.append((reload,i,oldload,prev))
            assert options
            reload,i,oldload,prev=min(options)
            visits.append((j,clock,reload))
            j,load,clock,mask=i,oldload,prev,before
        return list(reversed(visits))

    vehicles=sorted(case['sets']['M'],key=lambda m:(case['fixed_cost'][str(m)],m))[:case['fleet_limit']]
    @lru_cache(None)
    def fleet(mask,idx):
        if not mask:
            return 0,()
        if idx==len(vehicles):
            return int(bad),()
        # The cheapest vehicles can be numbered in order. Within k active
        # vehicles, force the smallest remaining task into the next subset.
        bit=mask&-mask
        best=(int(bad),())
        part=mask
        while part:
            if part&bit and part in finish:
                rem,plan=fleet(mask^part,idx+1)
                value=w1*speed*case['fixed_cost'][str(vehicles[idx])]+finish[part][0]+rem
                best=min(best,(value,(part,)+plan))
            part=(part-1)&mask
        return best
    optimal,parts=fleet(masks-1,0)
    assert optimal<bad
    routes=[];sum_cost=0;seen=[]
    for vid,part in zip(vehicles,parts):
        prev=0;clock=0;used=0
        visits=[dict(site=0,arrival_ticks=0,initial_depot=True)]
        cost=w1*speed*case['fixed_cost'][str(vid)]
        for j,arrival,reload in backtrack(part):
            if reload:
                visits[-1]['departure_ticks']=clock
                clock+=drive[prev][0];cost+=fare[prev][0]
                visits.append(dict(site=0,arrival_ticks=clock,reload=True))
                prev=0;used=0
            used+=qty[j];assert used<=cap and clock+drive[prev][j]<=arrival
            visits[-1]['departure_ticks']=arrival-drive[prev][j]
            penalty=max(0,low[j]-arrival,arrival-high[j])
            cost+=fare[prev][j]+w3*penalty
            visits.append(dict(site=j,arrival_ticks=arrival,load_since_reload=used,penalty_ticks=penalty))
            prev=j;clock=arrival+dt[j];seen.append(j)
        visits[-1]['departure_ticks']=clock
        cost+=fare[prev][0];clock+=drive[prev][0]
        visits.append(dict(site=0,arrival_ticks=clock,final_return=True))
        routes.append(dict(vehicle=vid,visits=visits,weighted_cost=str(Fraction(cost,speed))))
        sum_cost+=cost
    assert sorted(seen)==sites and sum_cost==optimal
    return dict(objective=str(Fraction(optimal,speed)),ticks_per_minute=speed,
                horizon_ticks=horizon,reachable_task_subsets=len(finish),timing_frontiers=sum(map(len,fronts)),
                transitions=transitions,routes=routes)
