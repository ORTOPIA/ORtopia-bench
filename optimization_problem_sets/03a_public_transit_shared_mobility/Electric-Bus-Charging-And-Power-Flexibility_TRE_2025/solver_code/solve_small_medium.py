"""P0481 small and medium. Solve three charging modes on minimum-fleet chains.

Requires NumPy, SciPy and NetworkX. Pass the instance and output JSON paths.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from fractions import Fraction as Q
import networkx as nx
from fractions import Fraction as F
from pathlib import Path as P
import json
import hashlib
import sys
import numpy as np
from scipy import sparse
import scipy.optimize as so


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
            arrival = (
                F(e["outbound_minutes"][trip], 2)
                if index == 0
                else F(e["deadhead_after_trip_km"][trips[index - 1]])
            )
            spent = rate * (arrival + F(e["service_km"][trip]))
            if index + 1 < len(trips):
                nxt = trips[index + 1]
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


def depot_mask(depart, returned, clocks):
    # A trip starting at minute 0 can require departing on the preceding date.
    # Demand/prices recur daily. Take each actual charging interval once.
    finish = 1440 + depart
    assert returned <= finish < returned + 1440
    return [t for t in clocks if returned <= t <= finish or returned <= t + 1440 <= finish]


def network(d, cap_mode):
    e = d["electric_bus"]
    a = d["apdn"]
    clocks = e["time_minutes"]
    T = len(clocks)
    K = 3600
    rows, rate = problem(d)
    dags = []
    g = nx.DiGraph()
    pool_size = len(rows)
    tariff = {t: F(v) for t, v in zip(clocks, a["market_base_price"])}
    assert T == 720 and clocks == list(range(0, 1440, 2))
    for b, row in enumerate(rows):
        j0 = row[0][0]
        j1 = row[-1][0]
        depart = d["start"][j0] - e["outbound_minutes"][j0]
        returned = d["end"][j1] + e["inbound_minutes"][j1]
        day0, depot, energy, _ = row[-1]
        row[-1] = (day0, depot, energy, depot_mask(depart, returned, clocks))
        dags.append(
            dict(
                first_trip=j0,
                last_trip=j1,
                depart=depart,
                returned=returned,
                absolute_window=[returned, 1440 + depart],
            )
        )
        for k, (trip, site, debt, ts) in enumerate(row):
            n = ("bus", b, k)
            q = debt * K
            assert q.denominator == 1
            g.add_node(n, demand=-int(q))
            if k + 1 < len(row):
                g.add_edge(n, ("bus", b, k + 1), weight=0, capacity=210 * K)
            for t in ts:
                s = ("s", site, t)
                h = rate[site] * K / T
                unit = tariff[t] * 100
                assert h.denominator == 1 and unit.denominator == 1
                g.add_edge(n, s, weight=int(unit), capacity=int(h))
                g.add_edge(
                    s,
                    "sink",
                    weight=0,
                    capacity=int(h) * (1 if cap_mode == "shared" else pool_size),
                )
    g.add_node("sink", demand=-sum(g.nodes[i].get("demand", 0) for i in g))
    val, flow = nx.network_simplex(g)
    labels = list(g)
    index = {v: i for i, v in enumerate(labels)}
    edges = []
    for n, v, att in g.edges(data=True):
        f = flow[n][v]
        if f < att["capacity"]:
            edges.append((index[n], index[v], att["weight"]))
        if f:
            edges.append((index[v], index[n], -att["weight"]))
    u, v, weight = np.array(edges, dtype=np.int64).T
    h = np.zeros(len(labels), dtype=np.int64)
    for _ in labels:
        prev = h.copy()
        np.minimum.at(h, v, prev[u] + weight)
        if np.array_equal(prev, h):
            break
    assert np.all(h[v] <= h[u] + weight)
    schedule = []
    for b, row in enumerate(rows):
        for i, (j, s, debt, ts) in enumerate(row):
            for t in ts:
                poww = F(flow[("bus", b, i)][("s", s, t)] * T, K)
                if poww:
                    schedule.append([b, j, s, t, str(poww)])
    lower = sum(F(h[index[n]]) * att.get("demand", 0) for n, att in g.nodes(data=True))
    lower += sum(
        att["capacity"] * min(0, att["weight"] + int(h[index[n]]) - int(h[index[v]]))
        for n, v, att in g.edges(data=True)
    )
    assert val == lower
    return dict(
        power=schedule,
        energy_cost=str(F(val * T, K * 100)),
        window_by_chain=dags,
        stage_potential=[
            [int(h[index["bus", b, k]]) for k in range(len(row))] for b, row in enumerate(rows)
        ],
        time_potential={
            s: [int(h[index[("s", s, t)]]) if ("s", s, t) in index else None for t in clocks]
            for s in rate
        },
        sink_potential=int(h[index["sink"]]),
        energy_quantum_denominator=K,
        tariff_scale=100,
    )


def unmasked(d):
    e = d["electric_bus"]
    a = d["apdn"]
    clocks = e["time_minutes"]
    T = len(clocks)
    rows, rate = problem(d)
    tariff = dict(zip(clocks, map(F, a["market_base_price"])))
    lowest = min(tariff.values())
    cheapest = [t for t in clocks if tariff[t] == lowest]
    power = []
    expense = F(0)
    offwindow = F(0)
    for b, row in enumerate(rows):
        req = sum(item[2] for item in row)
        first = row[0][0]
        last, site, _, _ = row[-1]
        depart = d["start"][first] - e["outbound_minutes"][first]
        ret = d["end"][last] + e["inbound_minutes"][last]
        allowed = set(depot_mask(depart, ret, clocks))
        flat = req * T / len(cheapest)
        inside = min(flat, rate[site])
        outside = [t for t in cheapest if t not in allowed]
        extra = req * T - inside * len(cheapest)
        assert extra == 0 or outside
        for t in cheapest:
            val = inside if t in allowed else inside + extra / len(outside)
            assert val >= 0 and (t not in allowed or val <= rate[site])
            if val:
                power.append([b, last, site, t, str(val)])
                if t not in allowed:
                    offwindow += val / T
        expense += req * T * lowest
    return dict(
        power=power,
        energy_cost=str(expense),
        off_window_kwh=str(offwindow),
        scope="Nonnegative charging but the printed in-window implication is the only power bound. No station sharing or off-window zero is imposed. Each bus charges just enough energy at the minimum price. Off-window power is physically inadmissible and is disclosed.",
    )


def pricing_flow(d, shared):
    buses, caps = problem(d)
    clocks = d["electric_bus"]["time_minutes"]
    nt = len(clocks)
    prices = list(map(F, d["apdn"]["market_base_price"]))
    price_at = dict(zip(clocks, prices))
    scale = 3600
    cost_scale = 100
    g = nx.DiGraph()
    total = 0
    for vehicle, route in enumerate(buses):
        for i, (trip, site, spent, times) in enumerate(route):
            supply = spent * scale
            assert supply.denominator == 1
            total += int(supply)
            node = ("b", vehicle, i)
            g.add_node(node, demand=-int(supply))
            if i + 1 < len(route):
                g.add_edge(node, ("b", vehicle, i + 1), capacity=210 * scale, weight=0)
            on_site = int(caps[site] * scale / nt)
            assert on_site == caps[site] * scale / nt
            for t in times:
                slot = ("s", site, t)
                cost = price_at[t] * cost_scale
                assert cost.denominator == 1
                g.add_edge(node, slot, capacity=on_site, weight=int(cost))
                g.add_edge(
                    slot, "end", capacity=on_site if shared else len(buses) * on_site, weight=0
                )
    g.add_node("end", demand=total)
    value, x = nx.network_simplex(g)

    # Nonnegative reduced costs on every residual arc certify optimality even
    # if all power variables may vary over the reals.
    nodes = list(g)
    ids = {n: i for i, n in enumerate(nodes)}
    arcs = []
    balances = defaultdict(int)
    primal = 0
    for a, b, attr in g.edges(data=True):
        f = x[a][b]
        w = attr["weight"]
        cap = attr["capacity"]
        assert 0 <= f <= cap
        balances[b] += f
        balances[a] -= f
        primal += f * w
        if f < cap:
            arcs.append((ids[a], ids[b], w))
        if f:
            arcs.append((ids[b], ids[a], -w))
    assert value == primal and all(balances[n] == g.nodes[n].get("demand", 0) for n in g)
    src, dst, wt = np.array(arcs, dtype=np.int64).T
    potentials = np.zeros(len(nodes), np.int64)
    for _ in range(len(nodes)):
        old = potentials.copy()
        np.minimum.at(potentials, dst, old[src] + wt)
        if np.array_equal(old, potentials):
            break
    assert np.all(potentials[dst] <= potentials[src] + wt)
    prices_by_stage = [
        [int(potentials[ids["b", v, k]]) for k in range(len(r))] for v, r in enumerate(buses)
    ]
    prices_by_site = {
        str(s): [int(potentials[ids[("s", s, t)]]) if ("s", s, t) in ids else None for t in clocks]
        for s in caps
    }
    sparse = []
    aggregate = defaultdict(F)
    for v, r in enumerate(buses):
        debt = F(0)
        for k, (trip, site, spent, times) in enumerate(r):
            debt += spent
            assert debt <= 210
            for t in times:
                power = F(x["b", v, k]["s", site, t] * nt, scale)
                if power:
                    sparse.append([v, trip, site, t, str(power)])
                    aggregate[site, t] += power
                    debt -= power / nt
            assert 0 <= debt <= 210
        assert debt == 0
    cost = F(value * nt, scale * cost_scale)
    assert sum(price_at[t] * p for (_, t), p in aggregate.items()) == cost
    obeys = all(p <= caps[s] for (s, _), p in aggregate.items())
    assert obeys or not shared
    return dict(
        cost=str(cost),
        shared_capacity_respected=obeys,
        charging_power=sparse,
        energy_units_per_kwh=scale,
        cost_units_per_price=cost_scale,
        dual_potential_by_stage=prices_by_stage,
        dual_potential_by_site=prices_by_site,
        dual_sink=int(potentials[ids["end"]]),
    )


def response(d, multiplier):
    net = d["apdn"]
    factors = list(map(F, net["demand_factors"]))
    prices = [multiplier * F(x) for x in net["market_base_price"]]
    c = F(net["customer_compensation_per_kwh"])
    ns = F(net["unserved_compensation_per_kwh"])
    upper = [F(net["individual_hour_cap_fraction"]) * v for v in factors]
    daycap = sum(factors) * F(net["shifted_or_curtailed_total_fraction"])
    order = sorted(range(len(factors)), key=lambda t: prices[t])
    low = 0
    high = len(order) - 1
    amount = F(0)
    shift = [F(0)] * len(order)
    cut = shift.copy()
    while low < high and prices[order[high]] - prices[order[low]] > c and amount < daycap:
        i, j = order[low], order[high]
        add = min(upper[i] - shift[i], upper[j] - cut[j], daycap - amount)
        assert add > 0
        shift[i] += add
        cut[j] += add
        amount += add
        low += shift[i] == upper[i]
        high -= cut[j] == upper[j]
    assert sum(cut) == sum(shift) == amount <= daycap and all(
        0 <= a <= u and 0 <= b <= u for a, b, u in zip(cut, shift, upper)
    )
    assert len(order) * ns > max(prices)
    adjustment = sum(p * (s - k) + c * k for p, s, k in zip(prices, shift, cut))
    # Dual for net-energy-zero shifts at two capped volumes. Let z be the
    # marginal low purchase cost, theta (nonnegative) the daily-cap rent.
    buckets = defaultdict(F)
    for price, cap in zip(prices, upper):
        buckets[price] += cap
    # At a completely consumed marginal time band choose any z in the dual
    # interval. Enumerating all marginal price levels keeps this check simple.
    dual = None
    for z in sorted(set(prices) | {p - c for p in prices}):
        thetas = {F(0)} | {max(F(0), p - c - z) for p in prices}
        for theta in sorted(thetas):
            # minimize (p-z) shift + (c-p+z+theta) cut - theta*daycap
            candidate = (
                sum(
                    u * (min(F(0), p - z) + min(F(0), c - p + z + theta))
                    for p, u in buckets.items()
                )
                - theta * daycap
            )
            if candidate == adjustment:
                dual = (z, theta)
                break
        if dual:
            break
    assert dual is not None
    return adjustment, dict(
        shift_per_kw_peak=list(map(str, shift)),
        cut_per_kw_peak=list(map(str, cut)),
        clearing_price=str(c),
        equilibrium_value="0",
        dual_energy=str(dual[0]),
        dual_capacity=str(dual[1]),
    )


def voltage_bounds(d):
    a = d["apdn"]
    e = d["electric_bus"]
    n = len(a["nodes"])
    L = n - 1
    rr = list(map(F, a["r_pu"]))
    xx = list(map(F, a["x_pu"]))
    dp = list(map(F, a["active_peak_kw"]))
    dq = list(map(F, a["reactive_peak_kvar"]))
    factors = list(map(F, a["demand_factors"]))
    peak = F(a["pv_capacity_kw"])
    base = F(a["base_kva"])
    max_load = sum(e["terminals_kw"].values()) + e["depot_kw"]
    phi = F(a["individual_hour_cap_fraction"])
    I = F(60)
    vmax = F(a["voltage_max_magnitude_pu"]) ** 2
    vmin = F(a["voltage_min_magnitude_pu"]) ** 2
    assert (
        F(a["source_voltage_magnitude_pu"]) ** 2 == vmax
        and min(dp + dq) >= 0
        and not any(a["capacitor_kvar"])
    )
    prefix = F(0)
    ub_loss = []
    min_prefix = []
    pbound = F(0)
    qbound = F(0)
    for k in range(L):
        plo = (
            sum(dp[k:]) * min(factors) * (1 - phi) - peak * sum(j >= k + 1 for j in a["pv_nodes"])
        ) / base
        phi_k = (sum(dp[k:]) * max(factors) * (1 + phi) + max_load) / base + sum(rr[k:]) * I
        qlo = sum(dq[k:]) * min(factors) / base
        qhi = sum(dq[k:]) * max(factors) / base + sum(xx[k:]) * I
        prefix += 2 * (rr[k] * plo + xx[k] * qlo) + (rr[k] ** 2 + xx[k] ** 2) * I
        min_prefix.append(prefix)
        ub_loss.append(2 * (rr[k] * phi_k + xx[k] * qhi) + (rr[k] ** 2 + xx[k] ** 2) * I)
        pbound = max(pbound, abs(plo), abs(phi_k))
        qbound = max(qbound, qhi)
    floor = vmax - sum(ub_loss)
    margin = I * floor - pbound**2 - qbound**2
    assert min(min_prefix) > 0 and floor > vmin and margin > 0
    return (
        dict(
            squared_current_each_branch=str(I),
            minimum_squared_voltage=str(floor),
            physical_lower=str(vmin),
            physical_upper=str(vmax),
            minimum_positive_prefix_drop=str(min(min_prefix)),
            minimum_cone_slack=str(margin),
            construction="For every scenario and time set PV to available capped nameplate, pick specified DR and charging powers. Set terminal residual P_33=p_33,Q_33=q_33; recurse (25),(26) to the root and (29) forwards with I=60 in per-unit. Bounds cover every component.",
        ),
        vmin,
        vmax,
    )


def coupled(d, ip, alternate):
    a = d["apdn"]
    sr = F(0)
    expect_market = F(0)
    n = len(a["nodes"])
    factors = list(map(F, a["demand_factors"]))
    nt = len(factors)
    price = list(map(F, a["market_base_price"]))
    pv = list(map(F, a["availability_by_minute"]))
    peak = sum(map(F, a["active_peak_kw"]))
    cap = a["pv_capacity_kw"]
    base_by_scenario = []
    dispatches = {}
    for w in a["scenarios"]:
        prob, mp, mv = map(F, (w["probability"], w["price_multiplier"], w["pv_multiplier"]))
        sr += prob
        expect_market += prob * mp
        if mp not in dispatches:
            dispatches[mp] = response(d, mp)
        change, _ = dispatches[mp]
        demand_cost = sum(p * mp * fac * peak for p, fac in zip(price, factors))
        solar_credit = sum(
            p * mp * len(a["pv_nodes"]) * cap * min(F(1), s * mv) for s, p in zip(pv, price)
        )
        base_by_scenario.append((prob, demand_cost - solar_credit + peak * change))
    assert sr == expect_market == 1
    fixed = sum(q * c for q, c in base_by_scenario)
    voltage, lo, hi = voltage_bounds(d)
    shared = pricing_flow(d, True)
    individual = pricing_flow(d, False)
    upper = fixed + F(shared["cost"])
    lower = fixed + F(individual["cost"])
    assert 0 < lower <= upper
    return dict(
        instance=d["metadata"]["instance_id"],
        input_sha256=sha256(ip.read_bytes()).hexdigest(),
        original_follower_objective="(33) subject to (35)-(40); payment is the positive bilinear term in coupled objective (41), with first-stage optimum fixed. Lower response is selected jointly as in the paper's KKT method.",
        coupled_second_stage_market_plus_payment=dict(
            global_lower=str(lower), feasible_upper=str(upper), absolute_gap=str(upper - lower)
        ),
        with_shared_station_nameplates=dict(global_lower=str(upper), achieved=str(upper), gap="0"),
        penalty_if_positive_part=dict(lower=str(lower), upper=str(upper), physical_violation="0"),
        if_signed_voltage_slack_is_allowed=dict(
            global_lower=str(lower - n * nt * a["voltage_penalty"] * (hi - lo)),
            feasible_upper=str(
                upper - n * nt * a["voltage_penalty"] * (F(voltage["minimum_squared_voltage"]) - lo)
            ),
            explanation="For each witness state choose delta=Vlower-V. The returned upper bound conservatively uses the lowest guaranteed V; the relaxed lower bound uses Vupper. Prices/payments follow (41).",
        ),
        energy_chains=[x["chain"] for x in d["transit_witness"]["chains"]],
        changed_first_stage_tie=alternate,
        upper_voltage_and_cones=voltage,
        expected_external_load_pv_and_dr_cost=str(fixed),
        shared_charging=shared,
        individual_charging_relaxation=individual,
        dr_by_market_multiplier={
            str(k): dict(adjustment_per_kw_peak=str(v), **policy)
            for k, (v, policy) in dispatches.items()
        },
    )


def economic_and_grid(case, cert, name):
    e = case["electric_bus"]
    a = case["apdn"]
    p = cert[name]
    chains = cert["energy_chains"]
    n = len(a["nodes"])
    T = len(e["time_minutes"])
    cb = {int(k): Q(v) for k, v in e["terminals_kw"].items()}
    cb[e["return_depot"]] = Q(e["depot_kw"])
    times = e["time_minutes"]
    charges = defaultdict(Q)
    loads = defaultdict(Q)
    site_load = defaultdict(Q)
    price = list(map(Q, a["market_base_price"]))
    for b, j, s, t, pow_text in p["charging_power"]:
        power = Q(pow_text)
        assert 0 < power <= cb[s] and t in times and j in chains[b]
        assert not charges[b, j, s, t]
        charges[b, j, s, t] = power
        site_load[s, t] += power
        loads[t] += power
    shared = all(x <= cb[s] for (s, t), x in site_load.items())
    if name == "shared_charging":
        assert shared
    # A first-stage solution needs one bus for each interval in its largest clique.
    ready = [
        u + v + w
        for u, v, w in zip(case["end"], case["service_duration"], case["deadhead_duration"])
    ]
    max_overlap = max(
        sum(start <= t < f for start, f in zip(case["start"], ready)) for t in case["start"]
    )
    assert (
        max_overlap == len(chains)
        and sorted(j for chain in chains for j in chain) == case["service_trips"]
    )
    for c in chains:
        assert all(ready[i] <= case["start"][j] for i, j in zip(c, c[1:]))
    pot = p["dual_potential_by_stage"]
    spot = p["dual_potential_by_site"]
    sink = p["dual_sink"]
    # Individual arc potentials give a check of the continuous min-cost LP dual,
    # independently of NetworkX and of the producing solver's integrality.
    q0 = p["energy_units_per_kwh"]
    c0 = p["cost_units_per_price"]
    dual = Q(0)
    rate = Q(e["rate_kwh_km"])
    used = set()
    for b, c in enumerate(chains):
        soc = Q(e["battery_kwh"]) * Q(e["upper_soc"])
        max_soc = soc
        floor = Q(e["battery_kwh"]) * Q(e["lower_soc"])
        for k, j in enumerate(c):
            incoming = (
                Q(e["outbound_minutes"][j], 2)
                if not k
                else Q(e["deadhead_after_trip_km"][c[k - 1]])
            )
            loss = rate * (Q(e["service_km"][j]) + incoming)
            if k + 1 < len(c):
                l = case["end"][j] + case["deadhead_duration"][j]
                u = case["start"][c[k + 1]] - case["deadhead_duration"][c[k + 1]]
                s = e["terminal_apdn_node"][j]
            else:
                loss += rate * Q(e["inbound_minutes"][j], 2)
                l = case["end"][j] + e["inbound_minutes"][j]
                u = times[-1]
                s = e["return_depot"]
            v = pot[b][k]
            dual += (sink - v) * loss * q0
            soc -= loss
            assert floor <= soc <= max_soc
            for h, t in enumerate(times):
                if not l <= t <= u:
                    continue
                power = charges.get((b, j, s, t), Q(0))
                if power:
                    used.add((b, j, s, t))
                soc += power / T
                dual += cb[s] * q0 / T * min(0, price[h] * c0 + v - spot[str(s)][h])
            assert floor <= soc <= max_soc
            if k + 1 < len(c):
                dual += Q(210 * q0) * min(0, v - pot[b][k + 1])
        assert soc == max_soc
    assert used == set(charges)
    for s in cb:
        for h, t in enumerate(times):
            v = spot[str(s)][h]
            if v is not None:
                maxpower = cb[s] * (1 if name == "shared_charging" else len(chains))
                dual += maxpower * q0 / T * min(0, v - sink)
    primal = sum(price[h] * loads[t] for h, t in enumerate(times))
    assert primal == Q(p["cost"]) == dual * T / (q0 * c0)

    factors = list(map(Q, a["demand_factors"]))
    pv = list(map(Q, a["availability_by_minute"]))
    peak_p = list(map(Q, a["active_peak_kw"]))
    peak_q = list(map(Q, a["reactive_peak_kvar"]))
    sbase = Q(a["base_kva"])
    r = list(map(Q, a["r_pu"]))
    x = list(map(Q, a["x_pu"]))
    assert a["branches"] == [[i, i + 1] for i in range(1, n)] and len(r) == len(x) == n - 1
    vmax = Q(a["source_voltage_magnitude_pu"]) ** 2
    vmin = Q(a["voltage_min_magnitude_pu"]) ** 2
    asserting = []
    economic = Q(0)
    sw = Q(0)
    capfrac = Q(a["individual_hour_cap_fraction"])
    budget = Q(a["shifted_or_curtailed_total_fraction"]) * sum(factors)
    cw = Q(a["customer_compensation_per_kwh"])
    unserved = Q(a["unserved_compensation_per_kwh"])
    for w in a["scenarios"]:
        pm, sm, prob = map(Q, (w["price_multiplier"], w["pv_multiplier"], w["probability"]))
        offer = cert["dr_by_market_multiplier"][str(pm)]
        lc = list(map(Q, offer["cut_per_kw_peak"]))
        ls = list(map(Q, offer["shift_per_kw_peak"]))
        gamma = Q(offer["dual_capacity"])
        z = Q(offer["dual_energy"])
        assert gamma >= 0 and T * unserved >= z and len(lc) == len(ls) == T
        cost = Q(0)
        bound = -gamma * budget
        grid_cost = Q(0)
        for h, t in enumerate(times):
            m = pm * price[h]
            u = factors[h] * capfrac
            assert 0 <= lc[h] <= u and 0 <= ls[h] <= u
            cost += (cw - m) * lc[h] + m * ls[h]
            bound += u * (min(0, cw - m + z + gamma) + min(0, m - z))
            grid_cost += m * (
                factors[h] * sum(peak_p)
                - len(a["pv_nodes"]) * a["pv_capacity_kw"] * min(1, pv[h] * sm)
            )
        assert (
            cost == bound == Q(offer["adjustment_per_kw_peak"]) and Q(offer["clearing_price"]) == cw
        )
        assert sum(lc) == sum(ls) <= budget
        economic += prob * (grid_cost + sum(peak_p) * cost + pm * primal)
        sw += prob
    assert sw == 1
    # Interval certificate for the full constructive solution of (25)-(32).
    # Conservative suffix load bounds apply simultaneously at all 720*16 times.
    # Both upper and lower voltage limits and every cone must follow.
    abs_bus = max(loads.values(), default=Q(0))
    for I in [60, 80, 100, 120, 160, 200, 320, 600]:
        low_drop = Q(0)
        high_drop = Q(0)
        minimum_low = None
        max_p = Q(0)
        max_q = Q(0)
        for b in range(n - 1):
            plow = (
                min(factors) * (1 - capfrac) * sum(peak_p[b:])
                - a["pv_capacity_kw"] * sum(s >= b + 1 for s in a["pv_nodes"])
            ) / sbase
            phigh = (max(factors) * (1 + capfrac) * sum(peak_p[b:]) + abs_bus) / sbase + sum(
                r[b:]
            ) * I
            qlow = min(factors) * sum(peak_q[b:]) / sbase
            qhigh = max(factors) * sum(peak_q[b:]) / sbase + sum(x[b:]) * I
            low_drop += 2 * (r[b] * plow + x[b] * qlow) + (r[b] ** 2 + x[b] ** 2) * I
            high_drop += 2 * (r[b] * phigh + x[b] * qhigh) + (r[b] ** 2 + x[b] ** 2) * I
            minimum_low = low_drop if minimum_low is None else min(minimum_low, low_drop)
            max_p = max(max_p, abs(plow), abs(phigh))
            max_q = max(max_q, qhigh)
        vfloor = vmax - high_drop
        cone = vfloor * I - max_p**2 - max_q**2
        if minimum_low >= 0 and vfloor >= vmin and cone >= 0:
            break
    else:
        raise AssertionError("Interval did not certify the complete radial witness")
    return dict(
        fleet_size=max_overlap,
        procurement_cost=max_overlap * case["procurement_unit_cost"],
        global_value_original_positive_payment=str(economic),
        zero_physical_voltage_penalty=True,
        shared_station_limits=shared,
        absolute_time_peak_kw=str(abs_bus),
        uniform_squared_current=I,
        min_squared_voltage_bound=str(vfloor),
        max_squared_voltage_bound=str(vmax),
        min_cone_slack=str(cone),
        model_evaluations=n * T * len(a["scenarios"]),
    )


def verify_night(d, record, mode, part, base):
    e = d["electric_bus"]
    a = d["apdn"]
    times = e["time_minutes"]
    nt = len(times)
    risk = d["apdn"]["scenarios"]
    rate = Q(e["rate_kwh_km"])
    cap = {int(k): Q(v) for k, v in e["terminals_kw"].items()}
    cap[7] = Q(e["depot_kw"])
    bytrip = defaultdict(dict)
    byclock = defaultdict(Q)
    bystation = defaultdict(Q)
    prices = dict(zip(times, map(Q, a["market_base_price"])))
    for v, j, s, t, vv in part["power"]:
        assert (s, t) not in bytrip[v, j] and t in prices and s in cap
        p = Q(vv)
        assert p > 0
        bytrip[v, j][s, t] = p
        byclock[t] += p
        bystation[s, t] += p
    direct = sum(prices[t] * p for t, p in byclock.items())
    assert direct == Q(part["energy_cost"])
    if mode == "shared":
        assert all(p <= cap[s] for (s, t), p in bystation.items())
    lower = Q(0)
    out_of_window = Q(0)
    early = Q(0)
    visited = set()
    K = 3600
    physical = mode != "unmasked_individual"
    if physical:
        assert part["energy_quantum_denominator"] == K and part["tariff_scale"] == 100
    for v, chain in enumerate(record["actual_chains"]):
        depart = d["start"][chain[0]] - e["outbound_minutes"][chain[0]]
        ret = d["end"][chain[-1]] + e["inbound_minutes"][chain[-1]]
        if physical:
            assert part["window_by_chain"][v]["absolute_window"] == [ret, 1440 + depart]
        soc = Q(e["upper_soc"]) * e["battery_kwh"]
        top = soc
        floor = Q(e["lower_soc"]) * e["battery_kwh"]
        for k, j in enumerate(chain):
            visited.add((v, j))
            used = bytrip[v, j]
            miles = (
                Q(e["outbound_minutes"][j], 2)
                if not k
                else Q(e["deadhead_after_trip_km"][chain[k - 1]])
            ) + Q(e["service_km"][j])
            if k + 1 < len(chain):
                s = e["terminal_apdn_node"][j]
                allowed = {
                    t
                    for t in times
                    if d["end"][j] + d["deadhead_duration"][j]
                    <= t
                    <= d["start"][chain[k + 1]] - d["deadhead_duration"][chain[k + 1]]
                }
            else:
                s = e["return_depot"]
                miles += Q(e["inbound_minutes"][j], 2)
                # Physical clock t lies on the after-return arc iff its forward
                # distance from return modulo one day does not exceed its length.
                allowed = {t for t in times if (t - ret) % 1440 <= 1440 + depart - ret}
            take = rate * miles
            soc -= take
            assert floor <= soc <= top
            for (site, t), p in used.items():
                assert s == site
                if physical or t in allowed:
                    assert p <= cap[s] and t in allowed
                else:
                    out_of_window += p / nt
                if k == len(chain) - 1 and t <= depart:
                    early += p / nt
            soc += sum(used.values(), Q(0)) / nt
            assert floor <= soc <= top
            if not physical:
                lower += take * nt * min(prices.values())
                continue
            h = part["stage_potential"][v][k]
            lower += (part["sink_potential"] - h) * take * K
            for t in allowed:
                price = prices[t] * 100
                hs = part["time_potential"][str(s)][t // 2]
                lower += cap[s] * K / nt * min(0, h - hs + price)
            if k + 1 < len(chain):
                lower += Q(210 * K) * min(0, h - part["stage_potential"][v][k + 1])
        assert soc == top
    assert visited == set(bytrip)
    if physical:
        for s in cap:
            m = 1 if mode == "shared" else len(record["actual_chains"])
            for hs in part["time_potential"][str(s)]:
                if hs is not None:
                    lower += cap[s] * m * K / nt * min(0, hs - part["sink_potential"])
        lower *= Q(nt, K * 100)
    else:
        assert out_of_window == Q(part["off_window_kwh"])
    assert lower == direct
    fin = Q(base["expected_external_load_pv_and_dr_cost"]) + direct
    assert fin == Q(part["market_and_follower_payment"])
    net = a["nodes"]
    dp = list(map(Q, a["active_peak_kw"]))
    dq = list(map(Q, a["reactive_peak_kvar"]))
    rs = list(map(Q, a["r_pu"]))
    xs = list(map(Q, a["x_pu"]))
    f = list(map(Q, a["demand_factors"]))
    gamma = Q(a["individual_hour_cap_fraction"])
    unit = a["base_kva"]
    vmax = Q(a["voltage_max_magnitude_pu"]) ** 2
    vmin = Q(a["voltage_min_magnitude_pu"]) ** 2
    for I in (60, 80, 100, 140, 200, 400, 600):
        pi = qi = Q(0)
        lowerdrop = upperdrop = Q(0)
        valid = True
        for k, (r, x) in enumerate(zip(rs, xs)):
            lp = (
                sum(dp[k:]) * min(f) * (1 - gamma)
                - a["pv_capacity_kw"] * sum(j >= k + 1 for j in a["pv_nodes"])
            ) / unit
            hp = (sum(dp[k:]) * max(f) * (1 + gamma) + max(byclock.values())) / unit + I * sum(
                rs[k:]
            )
            lq = sum(dq[k:]) * min(f) / unit
            hq = sum(dq[k:]) * max(f) / unit + I * sum(xs[k:])
            lowerdrop += 2 * (r * lp + x * lq) + (r * r + x * x) * I
            upperdrop += 2 * (r * hp + x * hq) + (r * r + x * x) * I
            valid = valid and lowerdrop >= 0
            pi = max(pi, abs(lp), abs(hp))
            qi = max(qi, hq)
        gap = (vmax - upperdrop) * I - pi**2 - qi**2
        if valid and vmax - upperdrop >= vmin and gap >= 0:
            break
    else:
        raise ValueError("Radial witness needs a sharper interval")
    return dict(
        global_economic_lower=str(fin),
        attained_economic_value=str(fin),
        gap="0",
        after_midnight_before_departure_kwh=str(early),
        outside_physical_depot_window_kwh=str(out_of_window),
        node_time_scenario_count=len(net) * len(times) * len(risk),
        squared_current=I,
        squared_voltage_lower=str(vmax - upperdrop),
        squared_voltage_upper=str(vmax),
        cone_slack_lower=str(gap),
        signed_slack_global_lower=str(fin + len(net) * nt * a["voltage_penalty"] * (vmin - vmax)),
        signed_slack_feasible_upper=str(
            fin + len(net) * nt * a["voltage_penalty"] * (vmin - vmax + upperdrop)
        ),
    )


def build(d, ip):
    i = d["metadata"]["instance_id"]
    cert = coupled(d, ip, True)
    verify = {
        name: economic_and_grid(d, cert, name)
        for name in ("individual_charging_relaxation", "shared_charging")
    }
    cyclic = {"actual_chains": cert["energy_chains"], "by_capacity": {}}
    fixed = F(cert["expected_external_load_pv_and_dr_cost"])
    certified = {}
    for name in ("individual", "shared", "unmasked_individual"):
        p = unmasked(d) if name == "unmasked_individual" else network(d, name)
        if "time_potential" in p:
            p["time_potential"] = {
                str(site): values for site, values in p["time_potential"].items()
            }
        p["market_and_follower_payment"] = str(fixed + F(p["energy_cost"]))
        cyclic["by_capacity"][name] = p
        certified[name] = verify_night(d, cyclic, name, p, cert)
    return dict(
        instance_id=i,
        status="certified_original_positive_payment_optima",
        objective={name: row["attained_economic_value"] for name, row in certified.items()},
        verified=verify,
        certificate=cert,
        cyclic_verified=certified,
        cyclic_certificate=cyclic,
    )


def get_chain(match, n, b):
    chains = []
    for j in sorted(match[n:]):
        row = []
        while j < n:
            row.append(j)
            j = match[j]
        chains.append(row)
    assert sorted(sum(chains, [])) == list(range(n))
    return chains


def solve(d, b, lam):
    e = d["electric_bus"]
    a = d["apdn"]
    n = len(d["start"])
    N = n + b
    ready = [sum(z) for z in zip(d["end"], d["service_duration"], d["deadhead_duration"])]
    clk = e["time_minutes"]
    T = len(clk)
    rate = F(e["rate_kwh_km"])
    P0 = e["return_depot"]
    tariff = [int(F(x) * 100) for x in a["market_base_price"]]
    assert all(F(x) * 100 == f for x, f in zip(a["market_base_price"], tariff))
    rateT = rate * T
    scale = 5
    assert (rateT * scale / 2).denominator == 1
    C = {}
    access = {}
    cols = []

    def arc(i, j, cost, site, available):
        C[i, j] = int(cost * scale)
        assert F(C[i, j]) == cost * scale
        for t in available:
            if tariff[t // 2] >= lam:
                continue
            access.setdefault((site, t), []).append(len(cols))
        cols.append((i, j))

    for i in range(n):
        depart = d["start"][i] - e["outbound_minutes"][i]
        returned = d["end"][i] + e["inbound_minutes"][i]
        for j in range(n, N):
            arc(j, i, rateT * F(e["outbound_minutes"][i], 2), P0, [t for t in clk if t <= depart])
            arc(i, j, rateT * F(e["inbound_minutes"][i], 2), P0, [t for t in clk if returned <= t])
        for j in range(n):
            if ready[i] > d["start"][j]:
                continue
            lo = d["end"][i] + d["deadhead_duration"][i]
            hi = d["start"][j] - d["deadhead_duration"][j]
            site = e["terminal_apdn_node"][i]
            arc(
                i,
                j,
                rateT * F(e["deadhead_after_trip_km"][i]),
                site,
                [t for t in clk if lo <= t <= hi],
            )
    cost0 = rateT * sum(map(F, e["service_km"])) * scale
    assert int(cost0) == cost0
    m = len(cols)
    l = len(access)
    caps = {int(k): q for k, q in e["terminals_kw"].items()}
    caps[P0] = e["depot_kw"]
    s = np.array([(lam - tariff[t // 2]) * caps[site] * scale for site, t in access], int)
    costs = np.array([C[p] for p in cols], int)
    row = np.array(cols).T
    eq = sparse.coo_matrix(
        (np.ones(2 * m), (np.r_[row[0], row[1] + N], np.tile(np.arange(m), 2))),
        shape=(2 * N, m + l),
    ).tocsr()
    entries = [(r, c) for r, idx in enumerate(access.values()) for c in idx]
    r, c = np.array(entries, dtype=int).T if entries else ([], [])
    ub = sparse.coo_matrix(
        (
            np.r_[np.ones(l), -np.ones(len(entries))],
            (np.r_[np.arange(l), r].astype(int), np.r_[np.arange(l) + m, c].astype(int)),
        ),
        shape=(l, m + l),
    ).tocsr()
    obj = np.r_[lam * costs, -s].astype(float)
    lp = so.linprog(
        obj,
        A_ub=ub,
        b_ub=np.zeros(l),
        A_eq=eq,
        b_eq=np.ones(2 * N),
        bounds=(0, 1),
        method="highs-ds",
    )
    assert lp.success
    # For any non-negative price q <= savings s, each used slot's discount
    # is bounded by q times the number of covering arcs plus s-q.
    q = np.clip(np.rint(-lp.ineqlin.marginals * 10000), 0, s * 10000).astype(np.int64)
    arc_cost = 10000 * lam * costs
    for qp, js in zip(q, access.values()):
        arc_cost[js] -= qp
    mat = np.full((N, N), 10**15, dtype=np.int64)
    mat[row[0], row[1]] = arc_cost
    _, match = so.linear_sum_assignment(mat)
    assert all((i, j) in C for i, j in enumerate(match))
    pp = [0] * N
    for _ in range(N):
        changed = False
        for i, j in cols:
            y = match[i]
            alt = int(pp[y] + mat[i, j] - mat[i, y])
            if pp[j] > alt:
                pp[j] = alt
                changed = True
        if not changed:
            break
    rr = [int(mat[i, j] - pp[j]) for i, j in enumerate(match)]
    assert all(rr[i] + pp[j] <= mat[i, j] for i, j in cols)
    exact = F(
        int(lam * cost0 * 10000 + sum(rr) + sum(pp) - sum(s * 10000 - q)), scale * 100 * 10000
    )

    def decomp(primal):
        weights = primal[:m].copy()
        result = []
        for _ in range(m):
            M = np.full((N, N), 1e12)
            M[row[0], row[1]] = np.where(weights > 1e-7, -weights, 1e9)
            _, match = so.linear_sum_assignment(M)
            if M[np.arange(N), match].max() > 0:
                break
            ids = [cols.index((i, j)) for i, j in enumerate(match)]
            wt = min(weights[ids])
            result.append(get_chain(list(map(int, match)), n, b))
            weights[ids] -= wt
            if weights.max() < 1e-7:
                break
        return result

    pool = decomp(lp.x)
    return exact, pool


def optimize(ip, output):
    d = json.loads(ip.read_bytes())
    if ip.resolve() == output.resolve():
        raise ValueError("Use a separate output path.")
    ready = [sum(z) for z in zip(d["end"], d["service_duration"], d["deadhead_duration"])]
    b = max(sum(a0 <= x0 < b0 for a0, b0 in zip(d["start"], ready)) for x0 in d["start"])
    assert (
        b > 0
        and d["procurement_unit_cost"] > 0
        and all(u0 > v0 for u0, v0 in zip(ready, d["start"]))
    )
    a = d["apdn"]
    e = d["electric_bus"]
    assert sum(F(s["probability"]) * F(s["price_multiplier"]) for s in a["scenarios"]) == 1
    assert len(e["time_minutes"]) == 720 and e["time_minutes"] == list(range(0, 1440, 2))
    assert all(F(t) >= F(6, 100) for t in a["market_base_price"])
    # Assignment and common-station dual across every first-stage tie with b buses.
    L0, pool0 = solve(d, b, 6)
    L1, pool1 = solve(d, b, 8 if b > 4 else 6)
    found = False
    for c in pool1 + pool0:
        if len(c) != b:
            raise ValueError("fleet")
        d["transit_witness"] = dict(chains=[{"chain": t} for t in c])
        if F(unmasked(d)["energy_cost"]) > L0:
            continue
        if F(network(d, "shared")["energy_cost"]) > L1:
            continue
        cur = build(d, ip)
        fixed = F(cur["certificate"]["expected_external_load_pv_and_dr_cost"])
        for name, v in [("individual", L0), ("shared", L1), ("unmasked_individual", L0)]:
            assert F(cur["objective"][name]) == fixed + v
        found = True
        break
    assert found
    packet = dict(
        schema_version="benchmark.template.v1",
        problem_id="P0481",
        instance_sha256=hashlib.sha256(ip.read_bytes()).hexdigest(),
        decisions=cur,
    )
    output.write_text(json.dumps(packet, ensure_ascii=False, allow_nan=False), encoding="utf8")


if __name__ == "__main__":
    if len(sys.argv) != 3 or not __debug__:
        raise SystemExit(__doc__)
    optimize(*map(P, sys.argv[1:]))
