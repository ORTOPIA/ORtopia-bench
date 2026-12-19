"""Exact fixed-chain charging under the additional shared-station nameplates.

Use (20)-(21)'s printed sum divided by the number of periods. A quantum
is 1/lcm(number of samples, all energy denominators) kWh. Flow represents
energy spent on an earlier trip that can be recovered at a later stop.
The depot window is the after-return interval used by the regenerated data.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
import math
from pathlib import Path
from time import perf_counter

import networkx as nx


def problem(d):
    e = d["electric_bus"]
    clocks = e["time_minutes"]
    ratings = {int(k): F(v) for k, v in e["terminals_kw"].items()}
    ratings[e["return_depot"]] = F(e["depot_kw"])
    rate = F(e["rate_kwh_km"])
    lanes = []
    for bus in d["transit_witness"]["chains"]:
        trips = bus["chain"]
        stops = []
        for index, trip in enumerate(trips):
            arrival = F(e["outbound_minutes"][trip], 2) if index == 0 else F(e["deadhead_after_trip_km"][trips[index-1]])
            spent = rate * (arrival + F(e["service_km"][trip]))
            if index + 1 < len(trips):
                nxt = trips[index+1]
                lo = d["end"][trip] + d["deadhead_duration"][trip]
                hi = d["start"][nxt] - d["deadhead_duration"][nxt]
                station = e["terminal_apdn_node"][trip]
            else:
                spent += rate * F(e["inbound_minutes"][trip], 2)
                lo = d["end"][trip] + e["inbound_minutes"][trip]
                hi = clocks[-1]
                station = e["return_depot"]
            stops.append((trip, station, spent, [t for t in clocks if lo <= t <= hi]))
        lanes.append(stops)
    return lanes, ratings


def solve(d):
    e = d["electric_bus"]
    nt = len(e["time_minutes"])
    lanes, ratings = problem(d)
    quantum = math.lcm(nt, *(x[2].denominator for lane in lanes for x in lane))
    total = sum(int(spent*quantum) for lane in lanes for _,_,spent,_ in lane)
    soc_spread = (F(e["upper_soc"]) - F(e["lower_soc"])) * e["battery_kwh"]
    # The battery lower limit holds even in the absence of all daytime charge.
    assert all(sum(row[2] for row in lane) <= soc_spread for lane in lanes)
    graph = nx.DiGraph()
    for b, lane in enumerate(lanes):
        for k, (_, station, spent, clocks) in enumerate(lane):
            stage = ("bus", b, k)
            graph.add_edge("source", stage, capacity=int(spent*quantum))
            if k+1 < len(lane):
                graph.add_edge(stage, ("bus", b, k+1), capacity=total+1)
            for t in clocks:
                slot = ("site", station, t)
                cap = ratings[station]*quantum/nt
                assert cap.denominator==1
                graph.add_edge(stage,slot,capacity=int(cap))
                graph.add_edge(slot,"sink",capacity=int(cap))
    flow_value, flow = nx.maximum_flow(graph, "source", "sink", flow_func=nx.algorithms.flow.dinitz)
    charge = []
    for b,lane in enumerate(lanes):
        for k, (trip,station,_,_) in enumerate(lane):
            for end,units in flow[("bus",b,k)].items():
                if isinstance(end,tuple) and end[0] == "site" and units:
                    charge.append([b,trip,station,end[2],str(F(units*nt,quantum))])
    # Recompute every energy and physical aggregate from the sparse power schedule.
    deficits = []
    by_trip = defaultdict(dict)
    by_station = defaultdict(F)
    for b,trip,station,t,p in charge:
        assert (station,t) not in by_trip[b,trip] and 0 < F(p) <= ratings[station]
        by_trip[b,trip][station,t] = F(p)
        by_station[station,t] += F(p)
    assert all(power<=ratings[station] for (station,_),power in by_station.items())
    for b,lane in enumerate(lanes):
        debt = F(0)
        for trip,station,spent,times in lane:
            debt += spent
            assert debt<=soc_spread
            used = by_trip[b,trip]
            assert all(s==station and t in times for s,t in used)
            debt -= sum(used.values(),F(0))/nt
            assert 0<=debt<=soc_spread
        deficits.append(str(debt))
    deficit=F(total-flow_value,quantum)
    assert deficit==sum(map(F,deficits))
    cut = None
    if deficit:
        cost, (left,right) = nx.minimum_cut(graph,"source","sink",flow_func=nx.algorithms.flow.preflow_push)
        cut_edges=[[str(u),str(v),graph[u][v]["capacity"]] for u in left for v in graph[u] if v in right]
        assert sum(x[2] for x in cut_edges)==cost==flow_value<total
        cut=dict(source_side=sorted(map(str,left)),crossing_edges=cut_edges,capacity_quanta=cost)
    return dict(implementable_under_shared_nameplates=(deficit==0),energy_quanta_per_kwh=quantum,
                required_kwh=str(F(total,quantum)),max_deliverable_kwh=str(F(flow_value,quantum)),
                unmet_kwh=str(deficit),unmet_by_chain_kwh=deficits,charging_power_kw=charge,
                maximum_observed_kw={s:str(max((p for (i,_),p in by_station.items() if i==s), default=0)) for s in ratings},
                minimum_cut=cut)
