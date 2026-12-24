import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from typing import NamedTuple


class Choice(NamedTuple):
    buses: tuple
    conventional: tuple
    scenarios: tuple
    time_plugs: tuple
    plugs: tuple
    passengers: int
    capital: int
    score: int


class SearchTimeExpired(Exception):
    pass


def main():
    started = time.monotonic()
    seconds = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    reserve = min(5.0, max(0.15, seconds * 0.05))
    deadline = started + max(0.0, seconds - reserve)

    def check_time():
        if time.monotonic() >= deadline:
            raise SearchTimeExpired

    with open(sys.argv[1], encoding="utf-8") as f:
        data = json.load(f)
    cp = data["completed_parameters"]
    routes = data["routes"]
    bt = {b["type_id"]: b for b in data["bus_types"]}
    sites = {j["stop_id"]: j for j in data["stops"]}
    stations = {t["substation_id"]: t for t in data["substations"]}
    J = list(sites)
    T = list(stations)
    ji = {j: i for i, j in enumerate(J)}
    charger, = data["charger_types"]
    c = charger["type_id"]
    plugs_per_point = int(charger.get("u_cc", 1))
    old_points = {j: sites[j]["n_opj"] for j in J}
    old_plugs = {j: old_points[j] * plugs_per_point for j in J}
    limit = {j: sites[j]["u_pj"] for j in J}
    depots = [j for j in J if sites[j]["is_depot"]]
    new_depots = [j for j in depots if old_points[j] == 0]
    depot_bit = {j: 1 << k for k, j in enumerate(new_depots)}
    old_sites = {j for j in J if old_points[j] or str(j) in cp["old_station_links"]}
    old_grids = set(cp["old_substations"])
    candidates = {j: tuple(cp["feasible_station_spots"][str(j)]) for j in J}
    forced = {t: j for j in J for t in cp["old_station_links"].get(str(j), [])}
    supply = {t: stations[t].get("u_t", 1) * stations[t]["p_t"] for t in T}
    grid_cost = {
        t: stations[t].get("ccpst", data["cost_parameters"]["substation_capital_cost"])
        for t in T
    }
    link_cost = data["connection_costs"]["per_connection"]
    capital_limit = data["cost_limits"][0]["cc"]
    operating_limit = data["cost_limits"][0]["uoc"]
    vcap = data["traditional_bus_capacities"]

    records = []
    for route in routes:
        r = route["route_id"]
        rk = str(r)
        scenarios_by_type = data["feasible_charging_scenarios"]["route_" + rk]
        B = [b for b in bt if "bus_" + b in scenarios_by_type and
             scenarios_by_type["bus_" + b].get("charger_" + str(c))]
        scenarios = [
            scenarios_by_type["bus_" + b]["charger_" + str(c)] for b in B
        ]
        relevant = set(route["stop_sequence"])
        for seq in scenarios:
            for s in seq:
                relevant.update(s["required_charging_stops"])
        local = [j for j in J if j in relevant and j not in depots]
        lt, ut = route["lt_r_ut_r"]
        cycle = cp["cycle_minutes"][rk]
        kinds = list(route["existing_vehicles"])
        nv0 = [
            data["existing_traditional_buses"][v]["count_per_route"]["route_" + rk]
            for v in kinds
        ]
        requirements = tuple(
            tuple(Fraction(str(cp["charging_minutes"][str(j)][b][str(c)])) / lt
                  for j in local)
            for b in B
        )
        records.append({
            "r": r, "B": B, "scenarios": scenarios, "J": local,
            "lt": lt, "ut": ut, "cycle": cycle, "V": kinds, "nv0": nv0,
            "demand": cp["demand_capacity"][rk], "requirements": requirements,
            "max_buses": math.floor(Fraction(cycle) / lt),
            "depot_bit": depot_bit.get(route["origin"], 0),
            "origin": route["origin"],
        })

    operating_constant = sum(cp["bus_annual_cost"][str(rec["r"])][b]
                             for rec in records for b in rec["B"])
    plug_denom = len(J) * plugs_per_point
    point_denom = sum(limit.values())
    power_denom = len(T)
    link_denom = len(J) * len(T)
    scale = math.lcm(plug_denom, point_denom, power_denom, link_denom,
                     *(rec["demand"] for rec in records))

    # Link choices serve to account for assignment and expense. The power
    # inequality below uses grid activation, not the chosen link destination.
    link_choices = []
    for t in T:
        if t in forced:
            link_choices.append((forced[t],))
        else:
            allowed = tuple(j for j in J if t in candidates[j])
            link_choices.append(allowed if t in old_grids else (None,) + allowed)
    links_options = []
    for destinations in itertools.product(*link_choices):
        links = {t: j for t, j in zip(T, destinations) if j is not None}
        new_grids = [t for t in links if t not in old_grids]
        nlinks = sum(j not in old_sites and t in candidates[j] for t, j in links.items())
        connection_capital = link_cost * sum(
            t not in old_grids and j not in old_sites for t, j in links.items()
        )
        available = tuple(sum(supply[t] for t in candidates[j] if t in links) for j in J)
        penalty = len(new_grids) * (scale // power_denom) + nlinks * (scale // link_denom)
        links_options.append((links, available, sum(grid_cost[t] for t in new_grids),
                              connection_capital, penalty))

    infrastructure_cache = {}

    def infrastructure(totals, active_depots):
        key = (totals, active_depots)
        if key in infrastructure_cache:
            return infrastructure_cache[key]
        np = {}
        nc = {}
        alpha = {}
        for j, total in zip(J, totals):
            if j in depots:
                if j in depot_bit:
                    alpha[j] = int(bool(active_depots & depot_bit[j]))
                    nc[j] = plugs_per_point * alpha[j]
                    np[j] = alpha[j]
                    if nc[j] > plugs_per_point - old_plugs[j]:
                        infrastructure_cache[key] = []
                        return []
                else:
                    np[j] = nc[j] = 0
            else:
                nc[j] = max(0, total - old_plugs[j])
                np[j] = max(0, (nc[j] + old_plugs[j] + plugs_per_point - 1)
                            // plugs_per_point - old_points[j])
            if np[j] + old_points[j] > limit[j]:
                infrastructure_cache[key] = []
                return []
        ns = {j: int(np[j] + old_points[j] > 0) for j in J if j not in old_sites}
        station_capital = sum(cp["station_capital"][str(j)] * ns[j] for j in ns)
        point_capital = charger["ccp_c"] * sum(np.values())
        station_running = sum(cp["station_operating"][str(j)] * ns[j] for j in ns)
        point_running = charger["vcp_c"] * sum(np.values())
        operating = operating_constant + station_running + point_running
        required = tuple(charger["p_c"] * (nc[j] + old_plugs[j]) for j in J)
        plug_point_penalty = (sum(nc.values()) * (scale // plug_denom)
                              + sum(np.values()) * (scale // point_denom))
        choices = []
        if operating <= operating_limit:
            for links, available, power_capital, connection_capital, penalty in links_options:
                if any(a < b for a, b in zip(available, required)):
                    continue
                capital = station_capital + point_capital + power_capital + connection_capital
                if capital <= capital_limit:
                    choices.append({
                        "capital": capital, "operating": operating,
                        "penalty": penalty + plug_point_penalty,
                        "nc": nc, "np": np, "ns": ns, "alpha": alpha, "links": links,
                        "available": available, "required": required,
                        "station_capital": station_capital, "point_capital": point_capital,
                        "power_capital": power_capital, "connection_capital": connection_capital,
                        "station_running": station_running, "point_running": point_running,
                    })
        choices.sort(key=lambda x: (x["capital"], x["penalty"]))
        frontier = []
        for choice in choices:
            if not frontier or choice["penalty"] < frontier[-1]["penalty"]:
                frontier.append(choice)
        infrastructure_cache[key] = frontier
        return frontier

    def inactive(rec):
        return Choice((0,) * len(rec["B"]), (0,) * len(rec["V"]),
                      (0,) * len(rec["B"]), (0,) * len(rec["J"]),
                      (0,) * len(J), 0, 0, 0)

    def route_choices(rec):
        check_time()
        B, local = rec["B"], rec["J"]
        demand = rec["demand"]
        cap = tuple(bt[b]["cap_b"] for b in B)
        cost = tuple(bt[b]["cbus_b"] for b in B)
        minimum_fleet = math.ceil(Fraction(rec["cycle"]) / rec["ut"])
        maximum_fleet = rec["max_buses"]
        allowance = tuple(limit[j] * plugs_per_point for j in local)
        local_index = {j: k for k, j in enumerate(local)}
        zero = (0,) * len(local)

        # A profile records the types with a selected scenario, and the
        # maximum time requirement at each charging site on this route.
        profiles = {(0, zero): ()}
        for k, seq in enumerate(rec["scenarios"]):
            alternatives = []
            for mask in range(1 << len(seq)):
                used = set()
                valid = True
                for si, s in enumerate(seq):
                    if mask & (1 << si):
                        stops = set(s["required_charging_stops"])
                        if stops & used:
                            valid = False
                            break
                        used.update(stops)
                if valid:
                    q = [0] * len(local)
                    for j in used:
                        if j in local_index:
                            h = local_index[j]
                            q[h] = rec["requirements"][k][h]
                    alternatives.append((mask, tuple(q)))
            nxt = {}
            for (allowed, q), representation in profiles.items():
                for mask, v in alternatives:
                    key = (allowed | (int(bool(mask)) << k),
                           tuple(max(a, b) for a, b in zip(q, v)))
                    if key not in nxt:
                        nxt[key] = representation + (mask,)
            profiles = nxt

        conventional = []
        for n in itertools.product(*(range(x + 1) for x in rec["nv0"])):
            pc = sum(x * vcap[v] for x, v in zip(n, rec["V"]))
            conventional.append((pc, sum(n), n))
        conventional.sort()
        conv_cache = {}

        def best_conventional(nbus, ebcap):
            key = (nbus, ebcap)
            if key not in conv_cache:
                conv_cache[key] = next(
                    ((pc, n) for pc, ct, n in conventional
                     if minimum_fleet <= nbus + ct <= maximum_fleet and pc + ebcap >= demand),
                    None,
                )
            return conv_cache[key]

        opt0 = inactive(rec)
        by_plugs = {opt0.plugs: {0: opt0}}
        for (allowed, q), chosen in profiles.items():
            check_time()
            if not allowed or any(Fraction(x).denominator != 1 for x in q):
                continue
            q = tuple(int(x) for x in q)
            lb = max([1] + [t - a for t, a in zip(q, allowance)])
            ub = min([maximum_fleet] + [t + a for t, a in zip(q, allowance)]
                     + [a for t, a in zip(q, allowance) if t > a])
            if lb > ub:
                continue
            eligible = [k for k in range(len(B)) if allowed & (1 << k)]
            nb = [0] * len(B)
            plugs_at_n = {}
            for nbus in range(lb, ub + 1):
                plugs = [0] * len(J)
                for j, t in zip(local, q):
                    plugs[ji[j]] = min(nbus, t)
                plugs_at_n[nbus] = tuple(plugs)

            def counts(k, nbus, ebcap, capital):
                if capital > capital_limit:
                    return
                if k == len(eligible):
                    if nbus < lb:
                        return
                    vc = best_conventional(nbus, ebcap)
                    if vc is None:
                        return
                    vc_cap, v = vc
                    passengers = min(ebcap, demand)
                    score = passengers * scale - vc_cap * (scale // demand)
                    plugs = plugs_at_n[nbus]
                    by_cost = by_plugs.setdefault(plugs, {})
                    previous = by_cost.get(capital)
                    # Keep inactive and active choices separate when
                    # activation affects a new depot.
                    if rec["depot_bit"] and previous is opt0:
                        return
                    if previous is None or score > previous.score:
                        by_cost[capital] = Choice(tuple(nb), v, chosen, q, plugs,
                                                  passengers, capital, score)
                    return
                b = eligible[k]
                for n in range(ub - nbus + 1):
                    nb[b] = n
                    counts(k + 1, nbus + n, ebcap + n * cap[b], capital + n * cost[b])
                nb[b] = 0

            counts(0, 0, 0, 0)
        result = []
        for options in by_plugs.values():
            best = None
            for capital, option in sorted(options.items()):
                if option is opt0 and rec["depot_bit"]:
                    result.append(option)
                    continue
                if best is None or option.score > best:
                    best = option.score
                    result.append(option)
        return sorted(result, key=lambda x: (-x.score, x.capital))

    best_key = None
    best_routes = None
    best_infra = None

    def evaluate(selection, totals, active_depots, bus_capital, route_score):
        nonlocal best_key, best_routes, best_infra
        for infra in infrastructure(totals, active_depots):
            capital = bus_capital + infra["capital"]
            if capital > capital_limit:
                break
            key = (route_score - infra["penalty"], -capital, -infra["operating"])
            if best_key is None or key > best_key:
                best_key = key
                best_routes = tuple(selection)
                best_infra = infra

    zero_totals = (0,) * len(J)
    evaluate([inactive(rec) for rec in records], zero_totals, 0, 0, 0)
    site_capacity = tuple(limit[j] * plugs_per_point for j in J)
    try:
        options = [route_choices(rec) for rec in records]
        order = sorted(range(len(records)), key=lambda i: len(options[i]))
        suffix = [0] * (len(order) + 1)
        for k in range(len(order) - 1, -1, -1):
            suffix[k] = suffix[k + 1] + options[order[k]][0].score
        selection = [None] * len(order)

        def search(k, totals, active_depots, capital, score):
            check_time()
            if best_key is not None and score + suffix[k] < best_key[0]:
                return
            if k == len(order):
                evaluate(selection, totals, active_depots, capital, score)
                return
            i = order[k]
            rec = records[i]
            for option in options[i]:
                future_score = score + option.score
                if best_key is not None and future_score + suffix[k + 1] < best_key[0]:
                    break
                future_capital = capital + option.capital
                if future_capital > capital_limit:
                    continue
                future_totals = tuple(a + b for a, b in zip(totals, option.plugs))
                if any(a > b for a, b in zip(future_totals, site_capacity)):
                    continue
                selection[i] = option
                depot_mask = active_depots | (rec["depot_bit"] if any(option.buses) else 0)
                search(k + 1, future_totals, depot_mask, future_capital, future_score)

        search(0, zero_totals, 0, 0, 0)
    except SearchTimeExpired:
        pass

    if best_routes is None:
        raise RuntimeError("No feasible decision found")

    full = {}
    indexing = {}

    def put(name, indices, ids, value):
        indexing[name] = indices
        full.setdefault(name, {})[",".join(map(str, ids))] = value

    used_types = set()
    route_summary = {}
    for rec, choice in zip(records, best_routes):
        r, B, local = rec["r"], rec["B"], rec["J"]
        active = int(any(choice.buses))
        put("y_r", ["r"], (r,), active)
        put("Z_r", ["r"], (r,), choice.passengers)
        nbus = sum(choice.buses)
        convcap = sum(vcap[v] * n for v, n in zip(rec["V"], choice.conventional))
        route_summary[str(r)] = {
            "existing_electric_buses": 0,
            "new_electric_buses": nbus,
            "remaining_conventional_buses": sum(choice.conventional),
            "remaining_conventional_passenger_capacity": convcap,
            "electric_passenger_contribution": choice.passengers,
        }
        for v, n in zip(rec["V"], choice.conventional):
            put("nv_rb", ["r", "b"], (r, v), n)
        stop_records = {}
        for b, n, seq, mask in zip(B, choice.buses, rec["scenarios"], choice.scenarios):
            used = int(n > 0)
            if used:
                used_types.add(b)
            put("n_brbc", ["r", "b", "c"], (r, b, c), n)
            put("y_rbc", ["r", "b", "c"], (r, b, c), used)
            put("y_rb", ["r", "b"], (r, b), used)
            for sidx, s in enumerate(seq):
                selected = int(bool(mask & (1 << sidx)))
                sid = s["scenario_id"]
                put("y_rbc_s", ["r", "b", "c", "s"], (r, b, c, sid), selected)
                stops = set(s["required_charging_stops"]) if selected else set()
                for j in local:
                    flag = int(j in stops)
                    put("y_jrbc_s", ["j", "r", "b", "c", "s"], (j, r, b, c, sid), flag)
                    stop_records[j, b] = stop_records.get((j, b), 0) + flag
            for j in local:
                put("y_jrbc", ["j", "r", "b", "c"], (j, r, b, c), stop_records[j, b])

        for h, (j, q) in enumerate(zip(local, choice.time_plugs)):
            ids = (j, r, c)
            dims = ["j", "r", "c"]
            put("nc_jrc_b", dims, ids, nbus)
            put("nc_jrc_ct", dims, ids, q)
            put("nc_jrc", dims, ids, choice.plugs[ji[j]])
            put("xi_jrc", dims, ids, int(q == 0))
            selected_type = next(
                (b for k, b in enumerate(B)
                 if q > 0 and rec["requirements"][k][h] * stop_records[j, b] == q),
                None,
            )
            for b in B:
                put("xi_jrbc", ["j", "r", "b", "c"], (j, r, b, c), int(b == selected_type))
            put("eta_jrc1", dims, ids, int(q <= nbus))
            put("eta_jrc2", dims, ids, int(q > nbus))

    for b in bt:
        put("y_bc", ["b", "c"], (b, c), int(b in used_types))
    infra = best_infra
    site_summary = {}
    for j in J:
        put("nc_jc", ["j", "c"], (j, c), infra["nc"][j])
        put("np_jc", ["j", "c"], (j, c), infra["np"][j])
        if j in infra["ns"]:
            put("ns_j", ["j"], (j,), infra["ns"][j])
        if j in infra["alpha"]:
            put("alpha_jc", ["j", "c"], (j, c), infra["alpha"][j])
        site_summary[str(j)] = {
            "existing_site": j in old_sites,
            "charger_type": c,
            "existing_charging_points": old_points[j],
            "new_charging_points": infra["np"][j],
            "existing_plugs": old_plugs[j],
            "new_plugs": infra["nc"][j],
            "required_power": infra["required"][ji[j]],
            "available_power": infra["available"][ji[j]],
        }
    grid_summary = {}
    for t in T:
        dest = infra["links"].get(t)
        put("beta_t", ["t"], (t,), int(t in infra["links"]))
        for j in J:
            put("gamma_tj", ["t", "j"], (t, j), int(dest == j))
        grid_summary[t] = {"existing": t in old_grids, "active": int(t in infra["links"]),
                           "linked_site": dest}

    bus_expense = sum(choice.capital for choice in best_routes)
    cap_breakdown = {
        "new_buses": bus_expense, "new_sites": infra["station_capital"],
        "new_charging_points": infra["point_capital"],
        "new_power_stations": infra["power_capital"], "new_links": infra["connection_capital"],
    }
    op_breakdown = {
        "constant_route_and_type_cost": operating_constant,
        "new_sites": infra["station_running"], "new_charging_points": infra["point_running"],
    }
    value = Fraction(sum(choice.score for choice in best_routes) - infra["penalty"], scale)
    output = {
        "instance_sha256": "63d993aa658e512cc6cd5a97f1613a8bea1d17579462b79b500b29beabb66a09",
        "problem_id": "P0159",
        "schema_version": "benchmark.template.v1",
        "objective": float(value),
        "decisions": {
            "full_values": full,
            "index_order": indexing,
            "encoding": {
                "keys": "Comma-separated instance IDs in the specified index order.",
                "omitted_entries": "Zero for in-domain indices; absent variable families have empty domains.",
                "units": {
                    "y_xi_eta_ns_alpha_beta_gamma": "binary",
                    "n_brbc_nv_rb": "buses",
                    "Z_r": "passengers",
                    "nc": "plugs",
                    "np": "charging points",
                    "power": "same units as p_c and p_t",
                    "cost": "instance currency units",
                },
            },
            "route_summary": route_summary,
            "site_summary": site_summary,
            "power_station_summary": grid_summary,
            "plugs_per_charging_point": {str(c): plugs_per_point},
            "capital_expense": sum(cap_breakdown.values()),
            "capital_limit": capital_limit,
            "capital_breakdown": cap_breakdown,
            "operating_expense": sum(op_breakdown.values()),
            "operating_limit": operating_limit,
            "operating_breakdown": op_breakdown,
        },
    }
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
