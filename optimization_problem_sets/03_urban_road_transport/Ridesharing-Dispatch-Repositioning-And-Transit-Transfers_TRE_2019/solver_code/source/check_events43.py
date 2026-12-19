"""Verify every dispatched option, physical rider, train connection, and optimal P2 transport."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import math
import json
import argparse
import sys
from check_timeline43 import timeline
from independent_routes43 import verify as independent_dispatch


def check_parked_p2(d,row,floor):
    from itertools import groupby
    idle=row['idle'];caps=d['relocation']['limits'];source=row['result']
    if source['status']!='proven_optimal':raise ValueError('Missing P2 witness')
    a=source['optimum']; w=a['W'];x=a['X'];service=list(map(F,row['service']));rates=list(map(F,row['rates']))
    assert all(len(v)==2 for v in [idle,caps,w,x,a['Y'],a['D'],a['S']]) and all(len(v)==2 for v in w+x)
    assert all(type(v) is int and v in (0,1) for r in x for v in r) and all(sum(r)==1 for r in x)
    assert all(type(v) is int and v>=floor for r in w for v in r)
    costs=d['relocation']['flow_cost']; theta=F(d['relocation']['theta'])
    times=[[F(v) for v in r] for r in row['zone_times']]
    assert theta>=0 and all(k>=0 for r in costs+times for k in r) and min(rates)>=0 and min(service)>0
    eta=F(d['queue']['eta']);assert d['queue']['b']==0 and 0<eta<1
    drawn=0
    for j,col in enumerate(a['Y']):
        if isinstance(col,list):
            runs=[(sum(1 for _ in g),F(z)) for z,g in groupby(col)]
        else:
            assert isinstance(col,dict) and set(col)=={'runs'}
            runs=[(r['length'],F(r['value'])) for r in col['runs']]
        assert runs and all(type(n) is int and n>0 and 0<=v<=1 for n,v in runs)
        assert sum(n for n,_ in runs)==caps[j] and all(a[1]>=b[1] for a,b in zip(runs,runs[1:]))
        assert max(x[0][j],x[1][j])<=runs[0][1]
        total=sum(n*v for n,v in runs);drawn+=total
        assert a['S'][j]==sum(w[j])<=idle[j] and a['D'][j]==w[0][j]+w[1][j]
        assert total<=idle[j]-a['S'][j]+a['D'][j] and total==a['resulting_units'][j]
        # Telescoping (6), using one certified lower bound per actual
        # breakpoint of the submitted monotone fractional occupancy vector.
        bound=F(0);m=0
        for k,(length,value) in enumerate(runs):
            m+=length;following=runs[k+1][1] if k+1<len(runs) else 0
            bound+=(value-following)*math.isqrt(int((1-eta)*m))
        assert sum(rates[i]*x[i][j] for i in (0,1))<=service[j]*bound
    assert drawn==sum(idle)
    value=sum(rates[i]*times[i][j]*x[i][j]+theta*costs[i][j]*w[i][j] for i,j in product((0,1),repeat=2))
    lower=sum(rates[i]*min(times[i]) for i in (0,1))+theta*floor*sum(map(sum,costs))
    assert value==F(source['objective'])==lower
    return dict(feasible=True,objective=str(value),checked_position_variables=sum(caps),certified_global_lower_bound=str(lower))


def p2(d,row,floor):
    if "parked_fleet" in d:return check_parked_p2(d,row,floor)
    idle=row['idle'];B=sum(idle);caps=d['relocation']['limits'];rates=list(map(F,row['rates']));service=list(map(F,row['service']))
    times=[[F(x) for x in r] for r in row['zone_times']];cost=d['relocation']['flow_cost'];theta=F(d['relocation']['theta'])
    rhos=[[(F(0),F(0))]+[tuple(map(F,x)) for x in k] for k in d['queue']['rho_root_enclosures']]
    # Each row of the integer transportation matrix has only two columns.
    # Enumerate four entries explicitly, keeping the cheapest matrix per total
    # number of idle vehicles at zone zero. This is independent of the solver's
    # minimum-transfer closed form and includes diagonal mandatory movements.
    options={}
    for a in range(floor,idle[0]-floor+1):
        for b in range(floor,idle[0]-a+1):
            for c in range(floor,idle[1]-floor+1):
                for e in range(floor,idle[1]-c+1):
                    n=idle[0]-b+c
                    if not(0<=n<=caps[0] and 0<=B-n<=caps[1]):continue
                    value=a*cost[0][0]+b*cost[0][1]+c*cost[1][0]+e*cost[1][1]
                    options[n]=min(options.get(n,value),value)
    low=None;high=None
    for n,move in options.items():
        ns=[n,B-n]
        zbound=[]
        for i,num in enumerate(ns):
            if not num:zbound.append((0,0));continue
            pts=rhos[i];lower=[];upper=[]
            for j in range(1,num+1):
                for k in range(num,len(pts)):
                    mix=F(0) if j==k else F(num-j,k-j)
                    lower.append((1-mix)*pts[j][0]+mix*pts[k][0]);upper.append((1-mix)*pts[j][1]+mix*pts[k][1])
            zbound.append((max(lower)*service[i],max(upper)*service[i]))
        for pair in product((0,1),repeat=2):
            loads=[sum(rates[k] for k,v in enumerate(pair) if v==z) for z in (0,1)]
            if any(z in pair and ns[z]==0 for z in (0,1)):continue
            value=sum(rates[k]*times[k][dest] for k,dest in enumerate(pair))+theta*move
            if all(loads[z]<=zbound[z][1] for z in (0,1)):low=value if low is None else min(low,value)
            if all(loads[z]<=zbound[z][0] for z in (0,1)):high=value if high is None else min(high,value)
    result=row['result']
    if high is None:
        assert low is None and result['status']=='proven_infeasible';return {'feasible':False}
    assert low==high==F(result['objective']) and result['status']=='proven_optimal'
    ans=result['optimum'];w=ans['W'];X=ans['X'];Y=[list(map(F,r)) for r in ans['Y']]
    for z in (0,1):
        assert sum(X[z])==1 and all(x in (0,1) for x in X[z])
        assert len(Y[z])==caps[z] and all(0<=v<=1 for v in Y[z]) and list(reversed(sorted(Y[z])))==Y[z]
        assert all(isinstance(v,int) and v>=floor for v in w[z])
        assert sum(w[z])==ans['S'][z]<=idle[z] and (w[0][z]+w[1][z])==ans['D'][z]
        assert sum(Y[z])==idle[z]-ans['S'][z]+ans['D'][z] and max(X[0][z],X[1][z])<=Y[z][0]
        mixture=[Y[z][j]-(Y[z][j+1] if j+1<len(Y[z]) else 0) for j in range(len(Y[z]))]
        assert sum(rates[i]*X[i][z] for i in (0,1))<=service[z]*sum(p*rhos[z][j+1][0] for j,p in enumerate(mixture))
    original=sum(rates[i]*times[i][j]*X[i][j]+theta*cost[i][j]*w[i][j] for i,j in product((0,1),repeat=2))
    assert original==low
    return dict(feasible=True,objective=str(low),enumerated_splits=len(options))


def verify(d,s):
    node={k:F(v['xy'][0]) for k,v in d['graph']['nodes'].items()};rl=list(map(F,d['graph']['road_time_per_unit_right_left']));walk=F(d['graph']['walk_time_multiplier'])
    def road(a,b):return abs(a-b)*rl[int(b<a)]
    trans={(t['entry'],t['exit']):t for t in d['transit']}
    events={v['id']:v for v in d['demand']['events']};delta=F(d['policy']['delta'])
    eta=F(d['queue']['eta']);b=d['queue']['b']
    for row in ([] if 'parked_fleet' in d else d['queue']['rho_root_enclosures']):
        for m,pair in enumerate(row,1):
            def inequality(x):
                return sum(F((m-k)*math.factorial(m)*m**b,math.factorial(k))/x**(m+b+1-k) for k in range(m))-1/(1-eta)
            a,z=map(F,pair);assert 0<a<=z and inequality(a)>=0>=inequality(z)
    reconstructed=defaultdict(lambda:[{'at':[],'served':[]} for _ in (0,1)])
    for past in d['history']:
        bin_no=math.floor(F(past['start'])/delta)
        for j in past['trips']:
            entry=reconstructed[bin_no][d['graph']['nodes'][j['origin']]['zone']]
            entry['at'].append(node[j['origin']]);entry['served'].append(F(j['dropoff'])-F(j['pickup']))
    dispatch={x['request']:x for x in s['dispatches']};assert len(dispatch)==len(s['dispatches'])
    for req,row in dispatch.items():
        now=F(row['time']);o,k=row['origin'],row['destination'];group=defaultdict(list)
        for rec in row['alternatives']:
            p,q=rec['pre'],rec['post'];mode=rec['mode'];a,b=rec['a'],rec['b']
            diff=sum(F(x['cost'])-F(x['prior_cost']) for x in (p,q) if x)
            if mode=='r':
                assert p['o']==o and p['d']==k and q is None;length=F(p['eta']);value=s['sign']*diff
            else:
                tr=trans[a,b];h=F(tr['headway']);ph=F(tr['phase']);tt=F(tr['in_train'])
                wi=0 if p else walk*road(node[o],node[a]);wo=0 if q else walk*road(node[b],node[k])
                assert bool(p)==(mode!='wtr') and bool(q)==(mode!='rtw')
                ready=now+(F(p['eta']) if p else wi)
                leave=ph+h*max(0,math.ceil((ready-ph)/h))
                length=F(q['eta']) if mode=='wtr' else leave+tt+(F(q['eta']) if q else wo)-now
                value=h/2+tt+wi+wo+s['sign']*diff
            assert F(rec['elapsed'])==length and F(rec['score'])==value;group[mode].append((length,value,a or '',b or ''))
        picked=min((min(c)[1],min(c)[0],mode) for mode,c in group.items())
        assert (F(row['score']),row['mode'])==(picked[0],picked[2])
        if req in events:assert now==F(events[req]['arrival'])
        reconstructed[math.floor(now/delta)][d['graph']['nodes'][o]['zone']]['at'].append(node[o])
    rail={v['root']:v for v in s['train_segments']};assert len(rail)==len(s['train_segments'])
    for root,r in rail.items():
        tr=trans[r['entry'],r['exit']];ready,leave,arr=map(F,(r['readiness'],r['depart'],r['arrival']))
        assert leave>=ready and leave-ready<tr['headway'] and ((leave-tr['phase'])%tr['headway'])==0 and arr==leave+tr['in_train']
        if r['mode']=='rtw' and root in s['finished']:assert F(s['finished'][root])==arr+walk*road(node[r['exit']],node[r['final']])
        elif root+'/exit' in dispatch:
            follow=dispatch[root+'/exit'];assert F(follow['time'])==arr and follow['origin']==r['exit'] and follow['destination']==r['final']
    picked={};dropped={};loads=defaultdict(set);physical=defaultdict(list)
    for r in s['riding_events']:
        x=F(r['x']);t=F(r['t']);j=r['job'];v=r['vehicle'];kind=r['action']
        assert t>=F(r['requested']) and dispatch[j]['assigned']==v
        if kind=='p':
            assert j not in picked and x==node[r['origin']];picked[j]=t;loads[v].add(j);assert len(loads[v])<=d['passenger_capacity']
        else:
            assert j in loads[v] and j not in dropped and x==node[r['destination']];loads[v].remove(j);dropped[j]=t
            reconstructed[math.floor(t/delta)][d['graph']['nodes'][r['origin']]['zone']]['served'].append(t-picked[j])
        physical[v].append((t,x))
    for r in s['relocation_movements']:
        if 'departing' in r:physical[r['departing']].append((F(r['t']),F(r['origin'])))
        elif 'arrived' in r:physical[r['arrived']].append((F(r['t']),F(r['x'])))
        else:physical[r['switched']].append((F(r['t']),F(r['x'])))
    for vehicle in d['fleet']:
        last_t=0;last_x=node[vehicle['location']]
        for t,x in sorted(physical[vehicle['id']]):
            assert road(last_x,x)<=t-last_t
            last_t,last_x=t,x
    p2s=[]
    for h,r in enumerate(s['relocations']):
        t=F(r['time']);assert t>max(h*delta,F(d['policy']['warmup'])) and h==r['epoch']
        for z in (0,1):
            wins=[q[z] for q in r['recent_three']]
            for j,win in enumerate(wins):
                expected=reconstructed[math.floor(t/delta)-3+j][z]
                assert all(Counter(map(F,win[k]))==Counter(expected[k]) for k in ('at','served'))
            projected=sum(1 for a,zone in r['anticipated_exits'].values() if zone==z and t<=F(a)<(math.floor(t/delta)+1)*delta)
            assert F(r['rates'][z])==sum(len(w['at']) for w in wins)/(3*delta)+projected/delta
            assert F(r['service'][z])==sum(F(len(w['served']),sum(map(F,w['served']))) for w in wins)/3
            assert F(r['centroids'][z])==sum(sum(map(F,w['at']))/len(w['at']) for w in wins)/3
        p2s.append(p2(d,r,s['W_min']))
    if s['halt'] is None:
        assert set(s['finished'])==set(events) and all(not x for x in loads.values())
        assert set(dispatch)==set(events)|{j+'/exit' for j,r in rail.items() if r['mode']=='rtr'}
        for j,row in dispatch.items():
            if row['assigned']:assert j in dropped
            if row['mode'] in ('r','wtr'):assert F(s['finished'][row['root']])==dropped[j]
        assert all(r['feasible'] for r in p2s)
    return dict(passed=True,completed=s['halt'] is None,verified_actions=len(dispatch),rides_checked=len(picked),
        trains_verified=len(rail),verified_relocations=p2s,served=s['served_original'],
        cross_event_timeline=timeline(d,s),independent_vehicle_and_option_menus=independent_dispatch(d,s))


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--solution',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();out=verify(json.loads(a.instance.read_bytes()),json.loads(a.solution.read_bytes()))
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(out,indent=2)+'\n','utf8')
