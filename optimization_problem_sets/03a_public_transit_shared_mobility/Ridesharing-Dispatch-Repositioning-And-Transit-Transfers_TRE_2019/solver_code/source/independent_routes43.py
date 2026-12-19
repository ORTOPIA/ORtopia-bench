"""Independent exact replay of P1 vehicle insertions and the station-pair menu."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil


@dataclass
class Tour:
    length: Q
    cost: Q
    pickup: dict
    dropoff: dict


class LineNetwork:
    def __init__(self, case):
        self.x = {k: Q(v['xy'][0]) for k, v in case['graph']['nodes'].items()}
        self.forward, self.reverse = map(Q, case['graph']['road_time_per_unit_right_left'])
        self.walk = Q(case['graph']['walk_time_multiplier'])
        self.capacity = case['passenger_capacity']
        self.gamma, self.beta = (Q(case['dispatch'][k]) for k in ('gamma', 'beta'))
        self.radius = Q(case['dispatch']['nearby_road_time'])
        self.stations = case['graph']['stations']
        self.k = case['dispatch']['station_k']
        self.vehicle_ids = {v['id'] for v in case['fleet']}
        self.timetable = {(v['entry'],v['exit']): (Q(v['phase']),Q(v['headway']),Q(v['in_train']))
                          for v in case['transit']}

    def drive(self, x, y):
        return (y-x)*self.forward if y>=x else (x-y)*self.reverse

    def between(self, a, b):
        return self.drive(self.x[a],self.x[b])

    def cost(self, length, journey):
        return self.gamma*length + (1-self.gamma)*(self.beta*length**2 + journey)

    def train(self, a, b, earliest):
        phase, gap, duration = self.timetable[a,b]
        return phase+max(0,ceil((earliest-phase)/gap))*gap+duration, gap/2+duration

    def sequence(self, state, jobs, steps, now, partial=False):
        x = Q(state['x'])
        clock = now
        occupied = set(state['aboard'])
        pickups, drops = {}, {}
        for passenger, kind in steps:
            job = jobs[passenger]
            pickup = kind=='p'
            assert pickup or kind=='d'
            dest = self.x[job['o' if pickup else 'd']]
            clock += self.drive(x,dest)
            x = dest
            if pickup:
                if passenger in occupied or passenger in pickups or passenger in drops or len(occupied)>=self.capacity:
                    return None
                clock = max(clock,Q(job.get('ready',job['requested'])))
                occupied.add(passenger)
                pickups[passenger] = clock
            elif passenger in occupied:
                occupied.remove(passenger)
                drops[passenger] = clock
            elif not partial:
                return None
        if occupied:
            return None
        if not partial and set(drops)!=set(jobs):
            return None
        elapsed = clock-now
        passenger_time = sum((t-Q(jobs[j]['requested']) for j,t in drops.items()),Q(0))
        return Tour(elapsed,self.cost(elapsed,passenger_time),pickups,drops)

    def insert(self, state, jobs, now):
        # An open drop-off tour on a directed line must reach both extreme points.
        # Construct the two sweeps, then follow the benchmark's deterministic
        # cheapest pickup insertion and improving 2-opt rules.
        left, right = [], []
        for j,job in jobs.items():
            dest = self.x[job['d']]
            if dest<Q(state['x']):
                left.append((-dest,j))
            else:
                right.append((dest,j))
        left, right = [[j for _,j in sorted(side)] for side in (left,right)]
        sweeps = []
        for order in (left+right,right+left):
            seq = tuple((j,'d') for j in order)
            val = self.sequence(state,jobs,seq,now,partial=True)
            if val:
                sweeps.append((val.length,seq))
        if not sweeps:
            return None
        _, current = min(sweeps)
        unpicked = set(jobs)-set(state['aboard'])
        for passenger in sorted(unpicked,key=lambda j:(Q(jobs[j]['requested']),j)):
            candidates = []
            for idx in range(current.index((passenger,'d'))+1):
                candidate = current[:idx]+((passenger,'p'),)+current[idx:]
                result = self.sequence(state,jobs,candidate,now,partial=True)
                if result:
                    candidates.append((result.length,result.cost,candidate))
            if not candidates:
                return None
            current = min(candidates)[2]
        while True:
            baseline = self.sequence(state,jobs,current,now)
            assert baseline is not None
            moves = []
            for lo,hi in combinations(range(len(current)+1),2):
                if hi-lo<2:
                    continue
                variant = current[:lo]+current[lo:hi][::-1]+current[hi:]
                val = self.sequence(state,jobs,variant,now)
                if val and (val.length,val.cost)<(baseline.length,baseline.cost):
                    moves.append((val.length,val.cost,lo,hi,variant))
            if not moves:
                return current,baseline
            current = min(moves)[-1]


def leg_menu(net, states, now, request, origin, destination, desired, sign, old_cost):
    rows = {}
    eligible = []
    for vehicle, state in states.items():
        if net.drive(Q(state['x']),net.x[origin])>net.radius:
            continue
        eligible.append(vehicle)
        assert request not in state['jobs']
        jobs = {**state['jobs'],request:dict(o=origin,d=destination,requested=desired,ready=desired)}
        option = net.insert(state,jobs,now)
        if option is None:
            continue
        itinerary, val = option
        prior = old_cost[vehicle]
        delay = val.dropoff[request]-now
        rows[vehicle] = dict(veh=vehicle,o=origin,d=destination,route=itinerary,cost=val.cost,
                             prior_cost=prior,delta=val.cost-prior,eta=delay,wait=val.pickup[request]-now,
                             ready=desired,rank=(sign*(val.cost-prior),val.dropoff[request],vehicle))
    best = min(rows,key=lambda v:(sign*rows[v]['delta'], rows[v]['eta'], v)) if rows else None
    return rows.get(best),rows,eligible


def compare_ride(row, actual):
    assert (row is None)==(actual is None)
    if row is None:
        return
    for k in ('veh','o','d'):
        assert actual[k]==row[k], (k,actual[k],row[k])
    for k in ('cost','prior_cost','eta','wait','ready','delta'):
        assert Q(actual[k])==row[k], (k,actual[k],row[k])
    assert tuple(map(tuple,actual['route']))==row['route']
    inc, drop, vehicle = actual['rank']
    assert (Q(inc),Q(drop),vehicle)==row['rank']


def event_menu(net, event, sign):
    now = Q(event['time'])
    states = event['before']['vehicles']
    assert set(states)==net.vehicle_ids
    req,origin,dest = (event[k] for k in ('request','origin','destination'))
    original = {}
    for vid,state in states.items():
        assert set(state['aboard'])<=set(state['jobs'])
        value = net.sequence(state,state['jobs'],state['route'],now)
        assert value is not None
        original[vid] = value.cost
        if state['relocating'] is not None:
            assert not state['jobs'] and not state['route']
            original[vid] = net.cost(net.drive(Q(state['x']),Q(state['relocating'])),Q(0))
    legs = {}

    def ride(a,b,release):
        key = (a,b,release)
        if key not in legs:
            legs[key] = leg_menu(net,states,now,req,a,b,release,sign,original)
        return legs[key][0]

    alternatives = {}
    direct = ride(origin,dest,now)
    if direct:
        alternatives['r',None,None] = (sign*direct['delta'],direct['eta'],direct,None)
    if event['root']==req:
        entry = sorted(net.stations,key=lambda s:(net.between(origin,s),s))[:net.k]
        exit_ = sorted(net.stations,key=lambda s:(net.between(s,dest),s))[:net.k]
        for a,b in product(entry,exit_):
            if (a,b) not in net.timetable:
                continue
            wi,wo = net.walk*net.between(origin,a),net.walk*net.between(b,dest)
            rail_arrival,rail_cost = net.train(a,b,now+wi)
            wtr = ride(b,dest,rail_arrival)
            if wtr:
                alternatives['wtr',a,b] = (rail_cost+wi+sign*wtr['delta'],wtr['eta'],None,wtr)
            pre = ride(origin,a,now)
            if not pre:
                continue
            alight,rail_cost = net.train(a,b,now+pre['eta'])
            alternatives['rtw',a,b] = (rail_cost+wo+sign*pre['delta'],alight+wo-now,pre,None)
            post = ride(b,dest,now)
            if post:
                alternatives['rtr',a,b] = (rail_cost+sign*(pre['delta']+post['delta']),
                                            alight+post['eta']-now,pre,post)
    seen = set()
    for record in event['alternatives']:
        key = record['mode'],record['a'],record['b']
        assert key not in seen and key in alternatives, key
        seen.add(key)
        score,elapsed,pre,post = alternatives[key]
        assert (Q(record['score']),Q(record['elapsed']))==(score,elapsed), (req,key,record,score,elapsed)
        compare_ride(pre,record['pre'])
        compare_ride(post,record['post'])
        for selected, displayed in ((pre,record['pre']),(post,record['post'])):
            if selected is not None:
                _,expected,_ = legs[selected['o'],selected['d'],selected['ready']]
                per_vehicle = displayed['by_vehicle']
                assert set(expected)==set(per_vehicle)
                for vid, calculated in expected.items():
                    compare_ride(calculated,per_vehicle[vid])
    assert seen==set(alternatives) and len(seen)==event['viable_options']
    fastest = {}
    for (mode,a,b),(score,duration,_,_) in alternatives.items():
        order = duration,score,a or '',b or ''
        if mode not in fastest or order<fastest[mode]:
            fastest[mode] = order
    recorded_menu = {m['mode']:(Q(m['elapsed']),Q(m['score']),m['a'] or '',m['b'] or '') for m in event['menu']}
    assert fastest==recorded_menu and len(fastest)==len(event['menu'])
    score,elapsed,mode = min((s,t,m) for m,(t,s,_,_) in fastest.items())
    _,_,a,b = fastest[mode]
    assert (mode,a or None,b or None,score)==(event['mode'],event['entry'],event['exit'],Q(event['score']))
    _,_,pre,post = alternatives[mode,a or None,b or None]
    selected = post if mode=='wtr' else pre
    assert selected and selected['veh']==event['assigned']
    assert (selected['o'],selected['d'])==(event['selected_ride_origin'],event['selected_ride_destination'])
    assert selected['route']==tuple(map(tuple,event['actual_inserted_route']))
    return legs,original,len(alternatives)


def verify(case, trace):
    network = LineNetwork(case)
    totals = Counter()
    for row in trace['dispatches']:
        legs, baselines, menus = event_menu(network,row,trace['sign'])
        totals.update(dispatches=1,vehicle_baselines=len(baselines),leg_problems=len(legs),mode_station_options=menus,
                      eligible_vehicle_insertions=sum(len(menu[2]) for menu in legs.values()),
                      feasible_vehicle_insertions=sum(len(menu[1]) for menu in legs.values()))
    return dict(passed=True,**totals)
