"""Source-scope fixed depot/port JRC feasible-plan search.

Search is a bounded constructive heuristic, not a reduced mathematical model or
an optimality certificate. The independent validator checks the full repaired
source-scope model. Historical general-OD code is not called.
"""
import argparse
import copy
import itertools
import json
import math
import time
from collections import Counter, defaultdict


def units_of(data):
    return [dict(d, unit_id=f"{d['id']}_{i+1}") for d in data["transport_demands"]
            for i in range(int(d["quantity"]))]


def all_paths(nodes, roads, origin, destination):
    adjacency = defaultdict(list)
    for r in roads:
        adjacency[r["from"]].append(r["to"])
    answer = []
    def visit(path):
        if path[-1] == destination:
            answer.append(path)
            return
        for n in adjacency[path[-1]]:
            if n not in path:
                visit(path + [n])
    visit([origin])
    return answer


def build_vehicle(data, vehicle, order, occupancy, route_rank):
    nodes = {n["id"]: n for n in data["nodes"]}
    roads = {(r["from"], r["to"]): r for r in data["edges"]}
    home, port = vehicle["designated_depot"], vehicle["designated_port"]
    rate = data["charging_parameters"]["charging_rate_per_time_unit"]
    horizon = min(data["time_horizon"], vehicle.get("driver_shift_end", data["time_horizon"]))
    cap = vehicle["battery_capacity"]
    if not order:
        return {"vehicle": vehicle["id"], "trips": [], "events": [], "unused": True}, occupancy
    position = home
    clock = int(vehicle.get("available_from", 0))
    soc = float(vehicle["initial_energy"])
    trips, events = [], []
    occupancy = dict(occupancy)
    pending = list(order)
    path_cache = {}
    while pending or position != home:
        destination = port if position == home else home
        job = pending[0] if pending and pending[0]["origin"] == position else None
        if job and job["destination"] != destination:
            return None
        loaded = job is not None
        suffix = "loaded" if loaded else "empty"
        paths = path_cache.setdefault((position, destination),
                                     all_paths(nodes, data["edges"], position, destination))
        paths = sorted(paths, key=lambda path: (
            sum(roads[a, b]["travel_time"] for a, b in zip(path, path[1:])),
            sum(roads[a, b]["energy_consumption_" + suffix] for a, b in zip(path, path[1:])),
            tuple(path)))
        # Route rank only changes heuristic construction. All simple paths
        # remain part of the current mathematical model.
        paths = paths[route_rank % len(paths):] + paths[:route_rank % len(paths)]
        selected = None
        for path in paths:
            t, e = clock, soc
            local_occ = dict(occupancy)
            local_events = []
            feasible = True
            for j, (a, b) in enumerate(zip(path, path[1:])):
                edge = roads[a, b]
                needed = edge["energy_consumption_" + suffix]
                if e + 1e-9 < needed:
                    # Initial charge is input; the source has no pre-first-trip
                    # arrival event, so do not invent pre-departure charging.
                    if not trips and j == 0:
                        feasible = False
                        break
                    count = math.ceil((needed - e - 1e-9) / rate)
                    if not nodes[a]["has_charging_station"] or e + count * rate > cap + 1e-9:
                        feasible = False
                        break
                    begin = t
                    while begin + count <= horizon and any(
                            local_occ.get((a, q), 0) >= nodes[a]["num_chargers"]
                            for q in range(begin, begin + count)):
                        begin += 1
                    if begin + count > horizon:
                        feasible = False
                        break
                    if begin > t:
                        local_events.append({"kind": "wait", "node": a, "start": t, "end": begin})
                    for q in range(begin, begin + count):
                        local_occ[a, q] = local_occ.get((a, q), 0) + 1
                    owner = len(trips) - 1 if j == 0 else len(trips)
                    local_events.append({"kind": "charge", "node": a, "start": begin,
                                         "end": begin + count, "trip": owner,
                                         "energy_before": e, "energy_after": e + count * rate})
                    e += count * rate
                    t = begin + count
                duration = int(edge["travel_time"])
                if t + duration > horizon:
                    feasible = False
                    break
                local_events.append({"kind": "travel", "from": a, "to": b,
                                     "start": t, "end": t + duration,
                                     "trip": len(trips), "loaded": loaded,
                                     "energy_before": e, "energy_after": e - needed})
                t += duration
                e -= needed
            if feasible:
                selected = (path, t, e, local_occ, local_events)
                break
        if selected is None:
            return None
        path, clock, soc, occupancy, added = selected
        travels = [x for x in added if x["kind"] == "travel"]
        trips.append({"trip": len(trips), "path": path,
                      "departure_period": travels[0]["start"],
                      "arrival_period": clock - 1,
                      "job": job["unit_id"] if job else None})
        events.extend(added)
        position = destination
        if job:
            pending.pop(0)
    return {"vehicle": vehicle["id"], "trips": trips, "events": events,
            "unused": False}, occupancy


def charging_decisions(data,plans,store=False):
    """Expand each submitted charging interval over the original node/period indicator grid."""
    import base64
    import numpy as np
    horizon=data['time_horizon'];width=(horizon+7)//8;count=0;violations=0
    for v in data['vehicles']:
        plan=plans[v['id']];slots=min(horizon,v.get('driver_shift_end',horizon))
        for index,trip in enumerate(plan['trips']):
            path=trip['path'];positions={node:i for i,node in enumerate(path)}
            expected=np.zeros((len(path),horizon),dtype=np.uint8)
            for event in plan['events']:
                if event['kind']=='charge' and event['trip']==index:
                    expected[positions[event['node']],event['start']:event['end']]=1
            count+=len(path)*slots
            if store:
                trip['charging_period_bits']=base64.b64encode(np.packbits(expected,axis=1,bitorder='little').tobytes()).decode('ascii')
            elif 'charging_period_bits' in trip:
                raw=base64.b64decode(trip['charging_period_bits'],validate=True)
                if len(raw)!=len(path)*width:raise ValueError('Charging period bitmap does not match the selected path and input horizon')
                actual=np.unpackbits(np.frombuffer(raw,dtype=np.uint8).reshape(len(path),width),axis=1,bitorder='little')
                violations+=int(np.count_nonzero(actual[:,:horizon]!=expected)+np.count_nonzero(actual[:,horizon:]))
    return dict(passed=violations==0,variables_lower_bound=count,constraints_lower_bound=count,disagreeing_entries=violations,
                scope='c[v,k,n,p] and its defining time-interval equality for each visited node, restricted to periods inside the actual vehicle shift')

def validate(data, result):
    """Independent full-model replay, not checks of solver-generated rows."""
    def finite_tree(value):
        if isinstance(value,dict):
            for v in value.values():finite_tree(v)
        elif isinstance(value,list):
            for v in value:finite_tree(v)
        elif isinstance(value,(int,float)) and not math.isfinite(float(value)):
            raise ValueError('Nonfinite candidate value')
    finite_tree(result)
    nodes = {x["id"]: x for x in data["nodes"]}
    roads = {(x["from"], x["to"]): x for x in data["edges"]}
    vehicles = {x["id"]: x for x in data["vehicles"]}
    units = {x["unit_id"]: x for x in units_of(data)}
    rate = data["charging_parameters"]["charging_rate_per_time_unit"]
    cost = data["cost_parameters"]
    violations = []
    served = Counter()
    latest = defaultdict(lambda: -math.inf)
    station = Counter()
    cost_labor = cost_charge = cost_tardy = 0.0
    max_residual = 0.0
    def check(ok, message):
        if not ok:
            violations.append(message)
    def residual(value, message):
        nonlocal max_residual
        max_residual = max(max_residual, abs(value))
        check(abs(value) <= 1e-8, message)
    check(set(result["plans"]) == set(vehicles), "vehicle coverage")
    for vid, v in vehicles.items():
        plan = result["plans"][vid]
        trips, events = plan["trips"], plan["events"]
        check(plan['vehicle']==vid and bool(plan['unused'])==(not trips),vid+': plan identity/unused flag')
        if not trips:
            check(not events, vid + ": unused vehicle has events")
            continue
        check(len(trips) % 2 == 0 and len(trips) <= 2*(min(data["time_horizon"],v.get("driver_shift_end",data["time_horizon"]))//2),
              vid + ": even contiguous trip count")
        check(bool(events) and events[-1]['kind']=='travel',vid+': no charge/wait after final arrival without next departure')
        pos = v["designated_depot"]
        soc = float(v["initial_energy"])
        cap = v["battery_capacity"]
        check(0 <= soc <= cap, vid + ": initial SOC")
        clock = None
        first = None
        charge_blocks = Counter()
        travel_by_trip = defaultdict(list)
        last_travel_trip = None
        for ev in events:
            a, b = ev["start"], ev["end"]
            check(isinstance(a, int) and isinstance(b, int) and b > a, vid + ": integer event time")
            if clock is None:
                check(ev["kind"] == "travel", vid + ": invented initial charging/wait")
                check(a >= v.get("available_from", 0), vid + ": availability")
                first = a
            else:
                check(a == clock, vid + ": continuous nonoverlapping time line")
            if ev["kind"] == "travel":
                check(ev["from"] == pos, vid + ": travel node continuity")
                edge = roads.get((ev["from"], ev["to"]))
                check(edge is not None, vid + ": absent road")
                if edge is None:
                    continue
                k = ev["trip"]
                check(isinstance(k,int) and 0 <= k < len(trips), vid + ": trip index")
                check(k == 0 if last_travel_trip is None
                      else k in (last_travel_trip, last_travel_trip + 1),
                      vid + ": trip chronology/contiguity")
                last_travel_trip = k
                loaded = trips[k]["job"] is not None
                check(ev["loaded"] == loaded, vid + ": loaded state changes within trip")
                check(b - a == edge["travel_time"], vid + ": travel time")
                residual(ev["energy_before"] - soc, vid + ": pre-travel SOC")
                soc -= edge["energy_consumption_loaded" if loaded else "energy_consumption_empty"]
                residual(ev["energy_after"] - soc, vid + ": post-travel SOC")
                travel_by_trip[k].append(ev)
                pos = ev["to"]
            elif ev["kind"] == "charge":
                check(ev["node"] == pos, vid + ": charging location")
                check(nodes[pos]["has_charging_station"] and nodes[pos]["num_chargers"] > 0,
                      vid + ": absent charger")
                owner = ev["trip"]
                check(isinstance(owner,int) and 0 <= owner < len(trips), vid + ": charge trip owner")
                check(owner == last_travel_trip, vid + ": charge owner must be actual latest arrival trip")
                check(pos in trips[owner]["path"][1:], vid + ": charge requires arrival")
                charge_blocks[owner, pos] += 1
                residual(ev["energy_before"] - soc, vid + ": pre-charge SOC")
                soc += rate * (b - a)
                residual(ev["energy_after"] - soc, vid + ": post-charge SOC")
                for t in range(a, b):
                    station[pos, t] += 1
                    cost_charge += rate * cost["charging_cost_per_energy_unit"] * data["time_of_use_factors"][str(t)]
            elif ev["kind"] == "wait":
                check(ev["node"] == pos, vid + ": wait node")
            else:
                violations.append(vid + ": unknown event")
            check(-1e-8 <= soc <= cap + 1e-8, vid + ": SOC bounds at every event")
            clock = b
        check(pos == v["designated_depot"], vid + ": final depot")
        check(clock <= min(data["time_horizon"], v.get("driver_shift_end", data["time_horizon"])),
              vid + ": horizon")
        check(all(count <= 1 for count in charge_blocks.values()), vid + ": charging block contiguity")
        for k, trip in enumerate(trips):
            origin = v["designated_depot"] if k % 2 == 0 else v["designated_port"]
            target = v["designated_port"] if k % 2 == 0 else v["designated_depot"]
            path = trip["path"]
            check(trip["trip"] == k and path[0] == origin and path[-1] == target,
                  vid + ": fixed pair/alternating direction")
            check(len(path) == len(set(path)), vid + ": trip has repeated node")
            travels = travel_by_trip[k]
            rebuilt = [travels[0]["from"]] + [x["to"] for x in travels] if travels else []
            check(path == rebuilt, vid + ": exact path witness")
            check(trip["departure_period"] == travels[0]["start"] and
                  trip["arrival_period"] == travels[-1]["end"] - 1, vid + ": arrival/departure convention")
            if k:
                check(trip["departure_period"] >= trips[k-1]["arrival_period"] + 1,
                      vid + ": connecting time")
            if trip["job"]:
                u = units.get(trip["job"])
                check(u is not None and u["origin"] == origin and u["destination"] == target,
                      vid + ": product eligibility/fixed OD")
                if u:
                    served[u["unit_id"]] += 1
                    latest[u["id"]] = max(latest[u["id"]], trip["arrival_period"])
        cost_labor += cost["driver_cost_per_time_unit"] * (clock - 1 - first)
    check(all(served[uid] == 1 for uid in units) and set(served) <= set(units),
          "every original positive demand unit delivered exactly once")
    for (n, t), count in station.items():
        check(count <= nodes[n]["num_chargers"], "finite charger capacity")
    for d in data["transport_demands"]:
        check(math.isfinite(latest[d["id"]]), "product latest unloading defined")
        if math.isfinite(latest[d["id"]]):
            cost_tardy += d["penalty_per_time_unit"] * max(0, latest[d["id"]] - d["expected_delivery_time"])
    objective = cost_labor + cost_charge + cost_tardy
    if result.get("objective") is not None:
        residual(objective - result["objective"], "objective recomputation")
    bitmap=None
    if data.get('charging_grid_encoding'):
        bitmap=charging_decisions(data,result['plans'])
        check(bitmap['passed'],'charging time grid must equal every submitted charging interval')
    return {"passed": not violations, "charging_grid_validation":bitmap, "violations": violations,
            "max_residual": max_residual, "objective_recomputed": objective,
            "cost_components": {"labor": cost_labor, "charging": cost_charge, "tardiness": cost_tardy},
            "demand_units": len(units), "served_units": sum(served.values()),
            "charging_periods": sum(station.values()),
            "constraints_checked": ["fixed depot-port, first depot/final depot",
                                   "contiguous alternating trips and simple paths",
                                   "all road durations and integer event times",
                                   "full/empty energy dynamics, every SOC bound",
                                   "charging after arrival/before departure, single contiguous block",
                                   "finite shared charging capacity at every period",
                                   "exact eligible full-truckload demand coverage",
                                   "latest product unloading and all three source objective terms"]}


def fleet_assignment(data,rank,shift=0):
    # The bounded assignment neighbourhood serves the physically earliest trucks
    # first, retaining original simple-path ranking, charge scheduling and SOC.
    home=data['fleet_dispatch']['principal_depot'];port=data['fleet_dispatch']['principal_port']
    main=sorted((v for v in data['vehicles'] if v['designated_port']==port),key=lambda v:(v['available_from'],v['id']))
    others=[v for v in data['vehicles'] if v['designated_port']!=port]
    orders=units_of(data);jobs=sorted((u for u in orders if u['origin']==home and u['destination']==port),
                                    key=lambda u:(u['expected_delivery_time'],-u['penalty_per_time_unit'],u['id']))
    extra=[u for u in orders if u['origin']!=home or u['destination']!=port]
    if len(main)!=len(jobs) or len(extra)!=1 or len(others)!=1:raise ValueError('Eligible port/truck groups do not match the booking bank')
    shift=shift%len(jobs)
    plans={};occupancy={}
    for truck,job in zip(main+others,jobs[shift:]+jobs[:shift]+extra):
        built=build_vehicle(data,truck,[job],occupancy,rank)
        if built is None:return None
        plan,occupancy=built;plans[truck['id']]=plan
    return {'plans':plans}


def solve_dispatch_fleet(data,time_limit):
    import time
    start=time.monotonic();best=None;tested=0
    for rank,shift in ((0,0),(0,1),(1,0)):
        if time.monotonic()-start>=time_limit:break
        trial=fleet_assignment(data,rank,shift);tested+=1
        if trial is None:continue
        cert=validate(data,trial)
        if not cert['passed']:raise ValueError(cert['violations'][:5])
        if best is None or cert['objective_recomputed']<best['objective']:
            trial['objective']=cert['objective_recomputed'];best=trial
    if best is None:raise ValueError('Could not construct a complete fleet itinerary before the deadline')
    charging_decisions(data,best['plans'],store=True)
    checked=validate(data,best);actual=checked['charging_grid_validation']
    if not checked['passed']:raise ValueError(checked['violations'][:5])
    n=sum(v['designated_port']==data['fleet_dispatch']['principal_port'] for v in data['vehicles'])
    best.update(status='feasible_heuristic',bound=None,gap=None,best_bound=None,optimality_proven=False,
        candidates_tested=tested,time_limit_seconds=time_limit,runtime_seconds=time.monotonic()-start,
        model_scope='Original fixed depot and port; all booking units, simple paths, charging intervals and full time/energy replay.',
        algorithm='Bounded joint assignment and itinerary search with original ranked simple paths and charging constructor.',
        solver_metadata={'native_optimizer_used':False,'selectable_first_trip_cargo_variables':n*n,
             'variables_lower_bound':n*n+actual['variables_lower_bound'],'constraints_lower_bound':actual['constraints_lower_bound'],
             'dimension_basis':'Original first outbound trip cargo indicators plus c[v,k,node,period] along the submitted paths; rows count the corresponding period membership equalities. Excludes all other source variables/rows.'},
        validation=checked)
    return best


def solve(data, time_limit=3600):
    if data.get("fleet_dispatch"):return solve_dispatch_fleet(data,time_limit)
    time_limit=min(3600,time_limit)
    started = time.monotonic()
    units = units_of(data)
    vehicles = data["vehicles"]
    eligible = [[v["id"] for v in vehicles
                 if {v["designated_depot"], v["designated_port"]} == {u["origin"], u["destination"]}]
                for u in units]
    if any(not x for x in eligible):
        return {"status": "input_error", "objective": None, "reason": "uncovered fixed depot-port pair"}
    best = None
    tested = 0
    timed_out = False
    # Exhaust assignments/orderings when small; path scheduling remains heuristic
    # and therefore no full-model optimality is asserted even if loops finish.
    for assignment in itertools.product(*eligible):
        lists = {v["id"]: [] for v in vehicles}
        for u, vid in zip(units, assignment):
            lists[vid].append(u)
        orders = [list(itertools.permutations(lists[v["id"]])) for v in vehicles]
        for order_tuple in itertools.product(*orders):
            orders_by_v = {v["id"]: order for v, order in zip(vehicles, order_tuple)}
            for vehicle_order in itertools.permutations(vehicles):
                for rank in range(3):
                    if time.monotonic() - started >= time_limit:
                        timed_out = True
                        break
                    plans, occupancy = {}, {}
                    feasible = True
                    for v in vehicle_order:
                        built = build_vehicle(data, v, orders_by_v[v["id"]], occupancy, rank)
                        if built is None:
                            feasible = False
                            break
                        plan, occupancy = built
                        plans[v["id"]] = plan
                    tested += 1
                    if feasible:
                        candidate = {"plans": plans}
                        certificate = validate(data, candidate)
                        if certificate["passed"]:
                            candidate["objective"] = certificate["objective_recomputed"]
                            if best is None or candidate["objective"] < best["objective"]:
                                best = candidate
                    if timed_out:
                        break
                if timed_out:
                    break
            if timed_out:
                break
        if timed_out:
            break
    if best is None:
        return {"status": "no_feasible_heuristic_found", "objective": None,
                "candidates_tested": tested, "runtime_seconds": time.monotonic() - started}
    best.update(status="feasible_heuristic", bound=None, gap=None,
                optimality_proven=False, candidates_tested=tested,
                time_limit_seconds=time_limit, search_time_limit_reached=timed_out,
                runtime_seconds=time.monotonic() - started,
                model_scope="source fixed depot-port, full repaired source model",
                algorithm="bounded constructive route/assignment search; no reduced-model optimality claim",
                inactive_generated_fields=["release_time", "loading_time", "unloading_time"],
                inactive_field_reason="Selected02/source assumes negligible handling and defines no product release constraint; these generated general-OD metadata remain archived but do not alter the selected model.")
    if data.get('charging_grid_encoding'):charging_decisions(data,best['plans'],store=True)
    best["validation"] = validate(data, best)
    if not best["validation"]["passed"]:best["status"]="validation_failed"
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("instance")
    parser.add_argument("--output", required=True)
    parser.add_argument("--time-limit", type=int, default=3600)
    args = parser.parse_args()
    data = json.load(open(args.instance, encoding="utf-8"))
    result = solve(data, args.time_limit)
    with open(args.output, "w", encoding="utf-8") as out:
        json.dump(result, out, ensure_ascii=False, indent=2)
    print(json.dumps({k: result.get(k) for k in
                      ["status", "objective", "runtime_seconds", "candidates_tested", "validation"]},
                     ensure_ascii=False))
