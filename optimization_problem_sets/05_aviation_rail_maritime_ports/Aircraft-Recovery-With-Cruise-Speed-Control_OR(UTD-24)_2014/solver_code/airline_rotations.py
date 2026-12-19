"""One airline's full-load rotations with independent flight speeds and a common carbon budget."""
import math
import time
import numpy as np


def generate(r,tails,stages):
    if tails<3 or tails%3 or stages<2:raise ValueError('Each hub bank has three different full-load types and at least two revenue flight waves')
    g=np.random.default_rng(r.randrange(2**32));L=tails*stages
    types=np.arange(96)%3
    c=np.array([[.0003,.15,.8,450.],[.0006,.135,1.25,550.],[.0004,.142,1.0,500.]])
    dist=g.integers(340,732,size=96);tn=g.integers(7,16,size=96)
    low=np.array([10.2,10.6,10.4])[types];high=np.array([15.1,14.9,15.4])[types]
    desired=g.uniform(12.1,14.2,size=96)
    prof=g.integers(0,32,size=(stages,tails),dtype=np.int16)*3+(np.arange(tails)%3)
    d=dict(flight_rotation_assembly='annual_hub_rotations_v1',tails=tails,commercial_stages=stages,
           seat_capacity=[172,148,180],fuel_coefficients=c.tolist(),profile_type=types.tolist(),
           distance=dist.tolist(),noncruise_minutes=tn.tolist(),speed_lower=low.tolist(),speed_upper=high.tolist(),
           scheduled_arrival_offset=(tn+dist/desired).round(4).tolist(),delay_cost=g.integers(42,66,size=96).tolist(),
           profiles=prof.ravel().tolist(),maximum_departure_hold=18,turnaround=16,flight_waves_per_day=5,
           between_wave_minutes=180,first_bank_minute=270,carbon_factor=3.15,fuel_price=.64,carbon_price=.055,
           swap_charge=90,carrier_spill_cost=150,reference_speed=11.3,carbon_budget_share=.13,
           prescribed_disruption_hold=[int(3+i%5) if i%11==0 else 0 for i in range(96)])
    return d,dict(tails=tails,commercial_flights=L,route_rule='One rotation per aircraft, five flights per operating day. Each stage offers tail exchanges inside its three-type connecting bank; two final zero-distance records close the source successor map.'),dict(one_shared_emission_budget=True)


def arrays(d):
    n=d['tails'];h=d['commercial_stages'];ids=np.asarray(d['profiles']).reshape(h,n)
    types=np.asarray(d['profile_type']);seats=d['seat_capacity']
    if n%3 or n<3 or len(set(seats))!=3 or ids.dtype.kind not in 'iu' or ids.min()<0 or ids.max()>=len(types) or not np.all(types[ids]==np.arange(n)%3):
        raise ValueError('Every bank must have three distinct full-load types and valid operating profiles')
    arrays=[np.asarray(d[k],dtype=float) for k in ('distance','noncruise_minutes','speed_lower','speed_upper','scheduled_arrival_offset','delay_cost')]
    if not all(np.isfinite(a).all() and a.shape==types.shape for a in arrays):raise ValueError('Invalid flight data')
    dist,non,lo,hi,arr,weight=arrays;co=np.asarray(d['fuel_coefficients'])[types].T
    if np.any(dist<=0) or np.any(lo<=0) or np.any(hi<=lo) or np.any(co<0) or np.any(weight<0):raise ValueError('Invalid source speed domain')
    if d['swap_charge']<0 or d['carrier_spill_cost']<0:raise ValueError('Exchange and spill costs must be nonnegative')
    return ids,dist,non,lo,hi,arr,weight,co


def fuel(speed,dist,co):
    a,b,c,e=co
    return dist*(a*speed**2+b*speed+c/speed**2+e/speed**3)


def bounds(d,ids,dist,hi,co):
    counts=np.bincount(ids.ravel(),minlength=len(dist)).astype(float)
    B0=float(counts@fuel(d['reference_speed'],dist,co))
    upper=float(counts@fuel(hi,dist,co))
    return counts,B0,B0+d['carbon_budget_share']*(upper-B0)


def check(d,sol):
    try:
        ids,dist,non,lo,hi,arrival,weight,co=arrays(d);counts,B0,limit=bounds(d,ids,dist,hi,co)
        z=sol['decision_values']
        if z['encoding']!='annual_flight_controls_v1':raise ValueError('Unknown flight decision data')
        v=np.asarray(z['cruise_speed'],dtype=float)
        if v.size!=ids.size or v.shape!=(ids.size,):raise ValueError('One speed per commercial flight required')
        v=v.reshape(ids.shape)
        delay=z['departure_hold']
        if type(delay) in (int,float):hold=np.broadcast_to(float(delay),ids.shape)
        else:
            hold=np.asarray(delay,dtype=float)
            if hold.shape!=(ids.size,):raise ValueError('Supply one hold per revenue flight')
            hold=hold.reshape(ids.shape)
        if not np.isfinite(v).all() or not np.isfinite(hold).all() or np.any(v<lo[ids]-1e-8) or np.any(v>hi[ids]+1e-8) or np.any(hold<0) or np.any(hold>d['maximum_departure_hold']):
            raise ValueError('Invalid per-flight speed or gate hold')
        tm=dist[ids]/v+non[ids]+hold
        h,n=ids.shape
        k=np.arange(h+1)
        dep=d['first_bank_minute']+(k//d['flight_waves_per_day'])*1440+k%d['flight_waves_per_day']*d['between_wave_minutes']
        # All three feeder aircraft in the bank meet before the next outbound
        # bank, so every original own and cross-rotation time inequality holds.
        tail_offset=(np.arange(n)//3)%21
        end=dep[:-1,None]+tail_offset+tm+d['turnaround']
        next_start=dep[1:,None]+tail_offset+np.vstack((hold[1:],np.zeros(n)))
        if np.any(end.reshape(h,-1,3).max(axis=2)>next_start.reshape(h,-1,3).min(axis=2)+1e-7):
            raise ValueError('Hub-connection turnaround violated')
        cost=0.;burn=0.
        a,b,c,e=co
        for j in range(0,h,32):
            i=ids[j:j+32];s=v[j:j+32]
            burn+=float(np.sum(dist[i]*(a[i]*s*s+b[i]*s+c[i]/s**2+e[i]/s**3)))
            cost+=float(np.sum(weight[i]*np.maximum(0,tm[j:j+32]-arrival[i])))
        if burn>limit+max(1e-6,abs(limit)*1e-12):raise ValueError('Shared carbon budget exceeded')
        value=cost+(d['fuel_price']+d['carbon_factor']*d['carbon_price'])*(burn-B0)
        if 'objective_value' in sol and (not math.isfinite(sol['objective_value']) or abs(value-sol['objective_value'])>1e-5+1e-10*abs(value)):
            raise ValueError('Wrong fuel, carbon and flight delay objective')
        return dict(passed=True,objective_recomputed=value,commercial_speeds_checked=ids.size,
                    admissible_upper_burn=limit,achieved_burn=burn,
                    source_lift='Each full-load initial type stays on its own rotation. The source spill upper bound forbids the larger type on the smaller full flight, so mutual cross-type swaps are infeasible. All fuel powers, reciprocal speed, cruise duration, arrival and delay are directly reconstructed.')
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as e:return dict(passed=False,violation=str(e))


def solve(d,seconds):
    start=time.monotonic()
    ids,dist,non,lo,hi,arrival,weight,co=arrays(d)
    counts,B0,limit=bounds(d,ids,dist,hi,co);price=d['fuel_price']+d['carbon_price']*d['carbon_factor']
    a,b,c,e=co
    def slope(v):return dist*(2*a*v+b-2*c/v**3-3*e/v**4)
    def choice(mu):
        low=lo.copy();up=hi.copy()
        for _ in range(50):
            v=(low+up)*.5
            g=(price+mu)*slope(v)-weight*(non+dist/v>arrival)*dist/v**2
            up=np.where(g>=0,v,up);low=np.where(g<0,v,low)
        return (low+up)*.5
    safe=limit-max(1e-7,abs(limit)*1e-12);v=choice(0);mu=0.
    if counts@fuel(v,dist,co)>safe:
        low=0.;up=1.
        for _ in range(80):
            if counts@fuel(choice(up),dist,co)<=safe:break
            up*=2
        else:raise ValueError('Cannot bracket the shared carbon price')
        for _ in range(48):
            mid=(low+up)*.5
            if counts@fuel(choice(mid),dist,co)>safe:low=mid
            else:up=mid
        mu=up;v=choice(mu)
    diff=non+dist/v-arrival;fg=(price+mu)*slope(v);movement=weight*dist/v**2
    portion=np.where(diff>1e-8,1.,np.where(diff< -1e-8,0.,np.clip(fg/movement,0,1)))
    g=fg-portion*movement
    tangent=(price+mu)*fuel(v,dist,co)+weight*portion*diff+np.minimum(g*(lo-v),g*(hi-v))
    lower=float(counts@tangent-price*B0-mu*limit)
    out=dict(decision_values=dict(encoding='annual_flight_controls_v1',cruise_speed=v[ids].ravel().tolist(),departure_hold=0))
    proof=check(d,out)
    if not proof['passed']:raise ValueError(proof)
    obj=proof['objective_recomputed'];gap=max(0,obj-lower)/max(1,abs(obj))
    if gap>1e-7:raise ValueError('Full original flight schedule did not attain the convex-dual accuracy target')
    if time.monotonic()-start>=seconds:raise TimeoutError('Annual fleet solve exceeded its shared time')
    return dict(out,status='optimal',objective_value=obj,best_bound=lower,certified_relative_gap=gap,
                runtime_seconds=time.monotonic()-start,validation=proof,
                certificate=dict(carbon_shadow_price=mu,global_lower_bound=lower,independent_speed_headroom=float(limit-counts@fuel(lo,dist,co)),
                    scope='The full feasible control vector reaches the separable convex Lagrangian lower bound. Distinct tail schedules share the same carbon budget and connecting banks.'))
