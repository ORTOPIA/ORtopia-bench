"""Fixed-route trains and competing feeder dispatches under observed demand."""
from bisect import bisect_left
import math
import time
import random


def build(raw,cases,seed,trains=120,origins=8):
    if cases<1 or trains<3 or not 1<=origins<=8:raise ValueError('Invalid single-corridor service dimensions')
    rng=random.Random(seed);S=22;spacing=24;d=raw['completed_model'];base=[1+spacing*i for i in range(trains)]
    raw['trains']=[dict(id=i,s_iu=2,iota_i1=spacing*i) for i in range(trains)];raw['stations']=[{'id':i} for i in range(S)]
    stock=[3+rng.randrange(4) for i in range(S)]
    d.update(stations=S,baseline_arrivals=base,train_order_ids=list(range(trains)),dwells=[2]*trains,shift_bounds=[[0,5] for i in base],
             initial_units=stock,depot_capacity=[k+8 for k in stock],max_formation=8,indexed_arrivals=True,scenarios=[])
    proba=[rng.uniform(.7,1.3) for _ in range(cases)];total=sum(proba);signatures=set()
    for sid,p in enumerate(proba):
        groups=[]
        for j in range(trains-1):
            for u in range(1,origins+1):
                offset=u*(2+d['running_time'])+2;arrival=base[j]+offset+rng.randint(1,3)
                size=rng.randint(1,2) if j%13 else rng.randint(8,13)
                groups.append(dict(id=len(groups),origin=u,destination=S-1,arrival=arrival,size=size))
        sig=tuple((g['arrival'],g['size']) for g in groups)
        if sig in signatures:raise ValueError('Repeated demand observation')
        signatures.add(sig);d['scenarios'].append(dict(id=sid,probability=p/total,passengers=groups))
    raw['feeder_market_encoding']='observed_feeder_minutes_v1';return raw


def demand_trips(d,tt,passengers):
    S=d['stations'];by_origin={u:[t['departure'][u] for t in tt] for u in range(1,S-1)};seen=set();entries=[]
    for p in passengers:
        u,v,t=p['origin'],p['destination'],p['arrival'];depart=by_origin[u];i=bisect_left(depart,t)
        if v!=S-1 or not 0<i<len(tt) or (u,i) in seen or not depart[i-1]<t<depart[i]-1:raise ValueError('The feeder indexing requires one nonterminal origin group per scheduled headway')
        seen.add((u,i));entries.append((p,i,depart[i]))
    return entries


def admissible(data,tt):
    d=data['completed_model'];count=0
    for sc in d['scenarios']:
        entries=demand_trips(d,tt,sc['passengers']);S=d['stations'];loads=[[0]*(S-1) for _ in tt]
        for p,i,dep in entries:
            for j in range(p['origin'],p['destination']):loads[i][j]+=p['size']
        base=[max(1,math.ceil(max(row)/d['capacity'])) for row in loads]
        if max(base)>d['max_formation'] or any(d['initial_units'][u]+max(base)>d['depot_capacity'][u] for u in range(1,S-1)):
            raise ValueError('The physical depot reserve does not cover every single service option')
        for p,i,dep in entries:
            f=max(1,math.ceil(p['size']/d['capacity']))
            if d['initial_units'][p['origin']]<f or d['max_formation']<f:raise ValueError('Insufficient vehicles for an individual served departure')
            count+=dep-p['arrival']
    return count


def solve(data,core,limit=3600):
    start=time.monotonic();d=data['completed_model'];S=d['stations'];tt=core.construct_timetable(d);out=[];expected=0.
    for sc in d['scenarios']:
        if time.monotonic()-start>limit:raise TimeoutError('No time remains for the shared fixed-route service')
        entries=demand_trips(d,tt,sc['passengers']);loads=[[0]*(S-1) for _ in tt];stock=list(d['initial_units'])
        for p,i,dep in entries:
            for j in range(p['origin'],p['destination']):loads[i][j]+=p['size']
        forms=[max(1,math.ceil(max(row)/d['capacity'])) for row in loads];current=[]
        for p,i,dep in sorted(entries,key=lambda z:z[0]['arrival']):
            u,v,t,n=p['origin'],p['destination'],p['arrival'],p['size'];dt=(v-u)*d['running_time'];fd=max(1,math.ceil(n/d['capacity']))
            if fd>min(stock[u],d['max_formation']):continue
            new=loads[i].copy()
            for k in range(u,v):new[k]-=n
            f=max(1,math.ceil(max(new)/d['capacity']))
            op=(f-forms[i])*.35*d['running_time']*(S-1)+(.55+.35*fd)*dt
            ride=tt[i]['arrival'][v]-dep
            pa=d['value_time']*n*(d['wait_weight']*(1-dep+t)+d['ride_weight']*(dt-ride))
            if d['zeta_pa']*pa+d['zeta_op']*op < -1e-8:
                stock[u]-=fd;loads[i]=new;forms[i]=f
                current.append(dict(origin=u,destination=v,departure=t+1,duration=dt))
        answer=core.evaluate(d,tt,sc['passengers'],current)
        if answer is None:raise ValueError('Full original passenger and stock replay rejected the dispatch')
        answer['scenario']=sc['id'];out.append(answer);expected+=sc['probability']*answer['objective']
    sol=dict(status='feasible_not_proven_optimal',objective=expected,bound=None,gap=None,timetable=tt,scenario_solutions=out,
             algorithm='Original chronological request insertion with exact single-market load and depot updates on one shared first-stage timetable.')
    sol['validation']=core._validation.check_solution(data,sol)
    if not sol['validation']['passed'] or time.monotonic()-start>limit:raise ValueError(sol['validation'])
    return sol
