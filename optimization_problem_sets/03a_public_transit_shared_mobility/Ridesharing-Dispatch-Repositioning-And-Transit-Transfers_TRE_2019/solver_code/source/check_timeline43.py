"""Independently replay vehicle state, dispatch triggers, transfers and post-epoch moves."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import count
import heapq
import math


from relocation import reserved_units, parked_representatives


def timeline(d,trace):
    node=d['graph']['nodes'];xy={k:F(v['xy'][0]) for k,v in node.items()}
    right,left=map(F,d['graph']['road_time_per_unit_right_left']);home=[xy[k] for k in d['graph']['home']]
    delta=F(d['policy']['delta']);warm=F(d['policy']['warmup']);walk=F(d['graph']['walk_time_multiplier'])
    trains={(x['entry'],x['exit']):x for x in d['transit']}
    def travel(a,b):return (b-a)*right if b>=a else (a-b)*left
    def train(a,b,ready):
        rec=trains[a,b];phase,h=F(rec['phase']),F(rec['headway'])
        start=phase+h*max(0,math.ceil((ready-phase)/h));return start,start+F(rec['in_train'])
    def canonical(v):
        if isinstance(v,dict):return {k:canonical(x) for k,x in v.items()}
        if isinstance(v,(tuple,list)):return [canonical(x) for x in v]
        return str(v) if isinstance(v,F) else v
    def same(a,b):assert canonical(a)==canonical(b),(canonical(a),canonical(b))
    cars={v['id']:dict(x=xy[v['location']],aboard=set(),route=[],jobs={},relocating=None) for v in d['fleet']}
    def visible():
        return {k:dict(x=v['x'],aboard=sorted(v['aboard']),route=v['route'],relocating=v['relocating'],
            jobs={j:{k:x[k] for k in ('o','d','requested','ready')} for j,x in v['jobs'].items()}) for k,v in cars.items()}
    clock=F(0);event_q=[];serial=count();finished={};pending={};halt=False
    idx=Counter()
    def add(t,kind,payload):heapq.heappush(event_q,(t,next(serial),kind,payload))
    def take(name):
        k=idx[name];idx[name]+=1;return trace[name][k]
    for e in d['demand']['events']:
        add(F(e['arrival']),'request',dict(id=e['id'],root=e['id'],o=e['origin'],d=e['destination']))
    def connection(ctx,ready):
        root,mode,a,b,dest=ctx;t,arr=train(a,b,ready)
        same(take('train_segments'),dict(root=root,mode=mode,entry=a,exit=b,readiness=ready,depart=t,arrival=arr,final=dest))
        if mode=='rtw':add(arr+walk*travel(xy[b],xy[dest]),'walk',root)
        if mode=='rtr':
            pending[root]=(arr,node[b]['zone'])
            add(arr,'exit',dict(id=root+'/exit',root=root,o=b,d=dest))
    def next_stop(car):
        if car['route']:
            j,act=car['route'][0];job=car['jobs'][j];target=xy[job['o'] if act=='p' else job['d']]
            due=clock+travel(car['x'],target)
            return (max(due,job['ready']) if act=='p' else due),target
        if car['relocating'] is not None:
            target=car['relocating'];return clock+travel(car['x'],target),target
        return None,None
    def predicted_drops(car):
        t,x=clock,car['x'];out={}
        for j,act in car['route']:
            job=car['jobs'][j];nx=xy[job['o'] if act=='p' else job['d']]
            t+=travel(x,nx);x=nx
            if act=='p':t=max(t,job['ready'])
            else:out[j]=t
        return out
    hist=defaultdict(lambda:[{'arrivals':[],'durations':[]} for _ in (0,1)])
    for b in d['history']:
        for j in b['trips']:
            row=hist[math.floor(F(b['start'])/delta)][node[j['origin']]['zone']]
            row['arrivals'].append(xy[j['origin']]);row['durations'].append(F(j['dropoff'])-F(j['pickup']))
    def check_epoch():
        nonlocal halt
        zwin=[hist[math.floor(clock/delta)-l] for l in (3,2,1)]
        if any(not z['arrivals'] or not sum(z['durations']) for bin_ in zwin for z in bin_):
            assert trace['halt'] and 'zero denominator' in trace['halt']['reason'] and F(trace['halt']['time'])==clock
            halt=True;return
        row=take('relocations');assert F(row['time'])==clock and row['epoch']==idx['relocations']-1
        occupied=[[],[]]
        for k,v in cars.items():
            if not v['route'] and v['relocating'] is None:occupied[min(range(2),key=lambda z:(abs(home[z]-v['x']),z))].append(k)
        assert row['idle']==[len(ids)+extra for ids,extra in zip(occupied,reserved_units(d))]
        projected=dict(pending)
        for car in cars.values():
            for j,t in predicted_drops(car).items():
                root,mode,a,b,_=car['jobs'][j]['context']
                if mode=='rtr':projected[root]=(train(a,b,t)[1],node[b]['zone'])
        same(row['anticipated_exits'],projected)
        centers=[sum(sum(b[z]['arrivals'])/len(b[z]['arrivals']) for b in zwin)/3 for z in (0,1)]
        same(row['centroids'],centers);scale=list(map(F,d['relocation']['zone_time_per_unit_right_left']))
        same(row['zone_times'],[[abs(a-b)*scale[int(b<a)] for b in centers] for a in centers])
        result=row['result']
        if result['status']=='proven_infeasible':
            assert trace['halt'] and trace['halt']['epoch']==row['epoch'];halt=True;return
        for z in (0,1):
            assert result['optimum']['W'][z][1-z]<=len(occupied[z])
            for k in sorted(occupied[z])[:result['optimum']['W'][z][1-z]]:
                same(take('relocation_movements'),dict(t=clock,departing=k,origin=cars[k]['x'],target=centers[1-z]))
                cars[k]['relocating']=centers[1-z]
    while not halt:
        due=[v for v,y in map(next_stop,cars.values()) if v is not None]
        if event_q:due.append(event_q[0][0])
        if not due:break
        new=min(due);assert new>=clock
        for v in cars.values():
            _,target=next_stop(v)
            if target is not None:
                x=v['x'];length=travel(x,target)
                if length<=new-clock:v['x']=target
                elif target>x:v['x']+=(new-clock)/right
                else:v['x']-=(new-clock)/left
        clock=new
        for vid,v in cars.items():
            while next_stop(v)[0]==clock:
                if not v['route']:
                    same(take('relocation_movements'),dict(t=clock,arrived=vid,x=v['x']));v['relocating']=None;break
                j,act=v['route'].pop(0);job=v['jobs'][j]
                same(take('riding_events'),dict(t=clock,vehicle=vid,job=j,action=act,x=v['x'],origin=job['o'],destination=job['d'],requested=job['requested']))
                if act=='p':
                    assert j not in v['aboard'] and len(v['aboard'])<d['passenger_capacity'] and clock>=job['ready']
                    v['aboard'].add(j);job['pickup']=clock
                else:
                    v['aboard'].remove(j);v['jobs'].pop(j)
                    hist[math.floor(clock/delta)][node[job['o']]['zone']]['durations'].append(clock-job['pickup'])
                    root,mode,_,_,_=job['context']
                    if mode in ('r','wtr'):finished[root]=clock
                    else:connection(job['context'],clock)
        if not event_q or event_q[0][0]!=clock:continue
        _,_,kind,e=heapq.heappop(event_q)
        if kind=='walk':finished[e]=clock;continue
        root,j,o,dest=e['root'],e['id'],e['o'],e['d']
        if kind=='exit':pending.pop(root)
        parked_representatives(d,cars)
        if idx['dispatches']==len(trace['dispatches']):
            assert trace['halt'] and trace['halt'].get('event')==j and F(trace['halt']['time'])==clock
            radius=F(d['dispatch']['nearby_road_time'])
            assert all(travel(v['x'],xy[o])>radius for v in cars.values())
            if kind=='request':
                k=d['dispatch']['station_k'];stations=d['graph']['stations']
                entry=sorted(stations,key=lambda s:(travel(xy[o],xy[s]),s))[:k]
                exits=sorted(stations,key=lambda s:(travel(xy[s],xy[dest]),s))[:k]
                for b in exits:
                    if any((a,b) in trains for a in entry):
                        assert all(travel(v['x'],xy[b])>radius for v in cars.values())
            halt=True;break
        row=take('dispatches');same(row['before']['vehicles'],visible());assert row['request']==j and F(row['time'])==clock
        assert row['root']==root and row['origin']==o and row['destination']==dest
        mode,a,b=row['mode'],row['entry'],row['exit'];ctx=(root,mode,a,b,dest);vid=row['assigned'];car=cars[vid]
        if car['relocating'] is not None:
            same(take('relocation_movements'),dict(t=clock,switched=vid,x=car['x']));car['relocating']=None
        if mode=='wtr':
            assert kind=='request';ready=clock+walk*travel(xy[o],xy[a]);connection(ctx,ready)
            wanted=train(a,b,ready)[1];pickup,drop=b,dest
        else:wanted=clock;pickup,drop=o,(dest if mode=='r' else a)
        assert row['selected_ride_origin']==pickup and row['selected_ride_destination']==drop
        car['jobs'][j]=dict(o=pickup,d=drop,ready=wanted,requested=wanted,context=ctx)
        car['route']=[list(stop) for stop in row['actual_inserted_route']]
        hist[math.floor(clock/delta)][node[o]['zone']]['arrivals'].append(xy[o])
        if clock>max(idx['relocations']*delta,warm):check_epoch()
    for name in ('riding_events','relocation_movements','train_segments','dispatches','relocations'):assert idx[name]==len(trace[name])
    same(finished,trace['finished']);same(clock,trace['final_event_time']);assert halt==bool(trace['halt'])
    if not halt:assert not pending and not event_q and all(not v['jobs'] and not v['route'] for v in cars.values())
    return dict(final_clock=str(clock),complete=not halt,**idx)
