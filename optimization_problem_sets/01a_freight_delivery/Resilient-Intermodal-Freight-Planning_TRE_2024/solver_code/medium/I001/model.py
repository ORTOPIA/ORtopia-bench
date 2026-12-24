import math

import gurobipy as gp
from gurobipy import GRB


def _arc_value(values, e):
    if isinstance(values, list):
        return values[e] if e < len(values) else 0.0
    return values.get(str(e), values.get(e, 0.0))


def _topological_order(outgoing, head):
    indegree = [0] * len(outgoing)
    for j in head:
        indegree[j] += 1
    order = [j for j, degree in enumerate(indegree) if degree == 0]
    for j in order:
        for e in outgoing[j]:
            h = head[e]
            indegree[h] -= 1
            if indegree[h] == 0:
                order.append(h)
    return order if len(order) == len(outgoing) else None


def _flow_support(topo, outgoing, tail, head, upper, origins, destinations, demand):
    eligible = [e for e, cap in enumerate(upper) if cap >= 1.0 - 1e-10]
    if topo is None:
        # Circulations can carry positive flow even without any delivered demand.
        return [eligible if r >= 1 else [] for r in demand]

    permitted = [False] * len(tail)
    for e in eligible:
        permitted[e] = True

    forward, backward, support = {}, {}, []
    for o, d, r in zip(origins, destinations, demand):
        if r < 1 or o == d:
            support.append([])
            continue
        if o not in forward:
            reached = {o}
            for j in topo:
                if j in reached:
                    for e in outgoing[j]:
                        if permitted[e]:
                            reached.add(head[e])
            forward[o] = reached
        if d not in backward:
            reached = {d}
            for j in reversed(topo):
                if any(permitted[e] and head[e] in reached for e in outgoing[j]):
                    reached.add(j)
            backward[d] = reached
        support.append([
            e for e in eligible if tail[e] in forward[o] and head[e] in backward[d]
        ])
    return support


def _binary_product(model, a, b):
    w = model.addVar(ub=1.0)
    model.addConstr(w <= a)
    model.addConstr(w <= b)
    model.addConstr(w >= a + b - 1)
    return w


def build_model(data):
    p = data["completed_model"]
    nodes, arcs, orders = p["nodes"], p["arcs"], p["orders"]
    N, E, K = range(len(nodes)), range(len(arcs)), range(len(orders))
    node_id = {node: j for j, node in enumerate(nodes)}
    tail = [node_id[a["origin"]] for a in arcs]
    head = [node_id[a["destination"]] for a in arcs]
    mode = [a["mode"] for a in arcs]
    origins = [node_id[k["origin"]] for k in orders]
    destinations = [node_id[k["destination"]] for k in orders]
    demand = [k["quantity"] for k in orders]
    due = [k["due"] for k in orders]

    outgoing = [[] for j in N]
    for e in E:
        outgoing[tail[e]].append(e)
    topo = _topological_order(outgoing, head)

    prep_fee, recovery_fee, discount_fee, implementation_time = 20000, 5000, 4000, 2
    budget = p["budget"]
    carbon = p["carbon_price"]
    transfer_price = p["transfer_cost"] + carbon * p["transfer_emission"]
    transfer_time = p["transfer_time"]
    lost_price, late_price = p["lost_cost"], p["delay_cost"]
    q = [a["capacity"] for a in arcs]
    v = [a["vehicle_capacity"] for a in arcs]
    fixed = [
        a["fixed_cost"] + (
            a["distance"] * a["road_vehicle_externality"]
            if a["mode"].lower() == "road" else 0.0
        )
        for a in arcs
    ]
    freight = [
        a["variable_cost"] + a["distance"] * (
            carbon * a["emission"] + a["social_per_unit"]
        )
        for a in arcs
    ]
    consolidation_price = [
        a["consolidation_cost"] + carbon * a["consolidation_emission"]
        for a in arcs
    ]
    prep_gain = [0.2 * cap for cap in q]
    recovery_gain = [0.5 * cap for cap in q]

    model = gp.Model("multimodal_disruption")
    can_prepare = int(budget >= prep_fee)
    fleet = model.addVars(E, vtype=GRB.INTEGER, name="fleet")
    prep = model.addVars(E, ub=can_prepare, vtype=GRB.BINARY, name="prep")
    prep_cost = prep_fee * prep.sum()
    first_stage_cost = gp.quicksum(fixed[e] * fleet[e] for e in E) + prep_cost
    objective = gp.LinExpr(first_stage_cost)
    scenes = []
    transfer_keys = [(k, j) for k in K for j in N if j != destinations[k]]

    for s, scenario in enumerate(p["scenarios"]):
        can_recover = int(s != 0 and budget >= recovery_fee)
        can_combine = can_prepare and can_recover and budget >= prep_fee + discount_fee
        base = [q[e] * (1.0 - _arc_value(scenario["reduction"], e)) for e in E]
        upper = [
            base[e] + max(
                0.0,
                prep_gain[e] if can_prepare else 0.0,
                recovery_gain[e] if can_recover else 0.0,
                prep_gain[e] + recovery_gain[e] if can_combine else 0.0,
            )
            for e in E
        ]
        delay = [_arc_value(scenario["delay"], e) for e in E]
        hours = [arcs[e]["time"] * (1.0 + delay[e]) for e in E]
        recovered_hours = [arcs[e]["time"] * (1.0 + 0.3 * delay[e]) for e in E]
        support = _flow_support(topo, outgoing, tail, head, upper, origins, destinations, demand)
        keys = [(k, e) for k in K for e in support[k]]
        bound = {(k, e): min(demand[k], upper[e]) for k, e in keys}

        suffix = "_" + str(s)
        recovery = model.addVars(E, ub=can_recover, vtype=GRB.BINARY, name="recovery" + suffix)
        total_vehicles = model.addVars(E, vtype=GRB.INTEGER, name="vehicles" + suffix)
        order_vehicles = model.addVars(K, E, vtype=GRB.INTEGER, name="order_vehicles" + suffix)
        consolidation = model.addVars(E, vtype=GRB.INTEGER, name="consolidation" + suffix)
        x = model.addVars(keys, ub=bound, name="flow" + suffix)
        z = model.addVars(keys, vtype=GRB.BINARY, name="arc_used" + suffix)
        unmet = model.addVars(K, ub=dict(enumerate(demand)), name="unmet" + suffix)
        transfer = model.addVars(transfer_keys, vtype=GRB.INTEGER, name="transfer" + suffix)
        arrival = model.addVars(K, name="arrival" + suffix)
        lateness = model.addVars(K, name="lateness" + suffix)

        standard_recovery_cost = recovery_fee * recovery.sum()
        spend = prep_cost + standard_recovery_cost
        if can_combine:
            for e in E:
                both = _binary_product(model, prep[e], recovery[e])
                spend += (discount_fee - recovery_fee) * both
        elif can_prepare and can_recover:
            for e in E:
                model.addConstr(prep[e] + recovery[e] <= 1)
        model.addConstr(spend <= budget)

        common_time = None
        if can_recover:
            common_time = model.addVar(name="implementation_time" + suffix)
            model.addConstr(common_time == implementation_time * recovery.sum())
        use_and_recover = {}
        by_arc = [[] for e in E]

        for k in K:
            o, d = origins[k], destinations[k]
            delivered = demand[k] - unmet[k]
            incoming_k, outgoing_k = {}, {}
            incoming_mode, outgoing_mode = {}, {}
            duration = gp.LinExpr()
            if common_time is not None:
                duration += common_time

            for e in support[k]:
                key = k, e
                f, active, count = x[key], z[key], order_vehicles[key]
                u = bound[key]
                h, t, m = head[e], tail[e], mode[e]
                by_arc[e].append(f)
                incoming_k.setdefault(h, []).append(e)
                outgoing_k.setdefault(t, []).append(e)
                incoming_mode.setdefault((h, m), []).append(f)
                outgoing_mode.setdefault((t, m), []).append(f)

                model.addConstr(f >= active)
                model.addConstr(f <= u * active)
                model.addConstr(f <= v[e] * count)
                model.addConstr(count >= active)
                if topo is not None:
                    model.addConstr(f <= delivered)

                # Valid final segment of the integer vehicle-use envelope.
                if u > v[e]:
                    last_count = math.ceil(u / v[e])
                    last_piece = u - (last_count - 1) * v[e]
                    if 1e-9 < last_piece < v[e] - 1e-9:
                        model.addConstr(
                            f <= last_piece * count + (u - last_count * last_piece) * active
                        )

                duration += hours[e] * active
                if can_recover and recovered_hours[e] != hours[e]:
                    product = _binary_product(model, active, recovery[e])
                    use_and_recover[key] = product
                    duration += (recovered_hours[e] - hours[e]) * product

            for j in sorted(incoming_k.keys() | outgoing_k.keys() | {o, d}):
                ins = incoming_k.get(j, ())
                outs = outgoing_k.get(j, ())
                sign = int(j == o) - int(j == d)
                if ins or outs or sign:
                    model.addConstr(
                        gp.quicksum(x[k, e] for e in outs)
                        - gp.quicksum(x[k, e] for e in ins) == sign * delivered
                    )
                if topo is not None and j != o and j != d and ins and outs:
                    if len(ins) == 1 and len(outs) == 1:
                        model.addConstr(z[k, ins[0]] == z[k, outs[0]])
                    else:
                        used_in = gp.quicksum(z[k, e] for e in ins)
                        used_out = gp.quicksum(z[k, e] for e in outs)
                        for e in ins:
                            model.addConstr(z[k, e] <= used_out)
                        for e in outs:
                            model.addConstr(z[k, e] <= used_in)

            for (j, m), terms in incoming_mode.items():
                if j != d:
                    model.addConstr(
                        transfer[k, j] >= gp.quicksum(terms)
                        - gp.quicksum(outgoing_mode.get((j, m), ()))
                    )
            duration += transfer_time * gp.quicksum(transfer[k, j] for j in N if j != d)
            model.addConstr(arrival[k] >= duration)
            model.addConstr(lateness[k] >= arrival[k] - due[k])

        for e in E:
            model.addConstr(total_vehicles[e] <= fleet[e])
            model.addConstr(consolidation[e] == order_vehicles.sum("*", e) - total_vehicles[e])
            if by_arc[e]:
                volume = gp.quicksum(by_arc[e])
                model.addConstr(volume <= v[e] * total_vehicles[e])
                model.addConstr(volume <= base[e] + prep_gain[e] * prep[e]
                                + recovery_gain[e] * recovery[e])
            elif base[e] < 0.0:
                model.addConstr(base[e] + prep_gain[e] * prep[e]
                                + recovery_gain[e] * recovery[e] >= 0.0)

        cost = (
            standard_recovery_cost + lost_price * unmet.sum()
            + late_price * lateness.sum() + transfer_price * transfer.sum()
            + gp.quicksum(consolidation_price[e] * consolidation[e] for e in E)
            + gp.quicksum(freight[e] * x[k, e] for k, e in keys)
        )
        probability = scenario["probability"]
        objective += probability * cost
        scenes.append({
            "probability": probability,
            "can_recover": can_recover,
            "base": base,
            "hours": hours,
            "recovered_hours": recovered_hours,
            "common_time": common_time,
            "use_and_recover": use_and_recover,
            "recovery": recovery,
            "total_vehicles": total_vehicles,
            "order_vehicles": order_vehicles,
            "consolidation": consolidation,
            "x": x,
            "z": z,
            "unmet": unmet,
            "transfer": transfer,
            "arrival": arrival,
            "lateness": lateness,
            "spend": spend,
            "cost": cost,
        })

    model.setObjective(objective, GRB.MINIMIZE)
    model.update()
    context = {
        "fleet": fleet,
        "prep": prep,
        "first_stage_cost": first_stage_cost,
        "nodes": nodes,
        "destinations": destinations,
        "arc_count": len(arcs),
        "scenes": scenes,
    }
    if budget >= 0 and all(cap >= 0 for scene in scenes for cap in scene["base"]):
        _initialize(
            model, context, topo, outgoing, head, mode, origins, demand, due,
            q, v, fixed, freight, consolidation_price, transfer_price, transfer_time,
            lost_price, late_price, budget, recovery_gain, recovery_fee, implementation_time,
        )
    return model, context


def _truck_count(volume, size):
    return max(0, math.ceil(volume / size - 1e-10))


def _route(
    topo, outgoing, head, mode, origin, destination, amount, due, capacity, hours,
    current_volume, current_fleet, v, fixed, freight, consolidation_price,
    transfer_price, transfer_time, lost_price, late_price, probability, share,
    implementation,
):
    # A forward pass on the DAG gives a candidate unsplit route for the start.
    labels = [{} for _ in outgoing]
    labels[origin][None] = (0.0, implementation, -1, None, -1)
    transfer_units = math.ceil(amount)
    for j in topo:
        if j == destination or not labels[j]:
            continue
        for e in outgoing[j]:
            new_volume = current_volume[e] + amount
            if new_volume > capacity[e]:
                continue
            old_count = _truck_count(current_volume[e], v[e])
            new_count = _truck_count(new_volume, v[e])
            count_change = new_count - old_count
            order_count = _truck_count(amount, v[e])
            increment = (
                amount * freight[e] + (order_count - count_change) * consolidation_price[e]
            )
            step = probability * increment + share * fixed[e] * max(0, new_count - current_fleet[e])
            target, next_mode = head[e], mode[e]
            for previous_mode, label in labels[j].items():
                score, elapsed = label[0] + step, label[1] + hours[e]
                if previous_mode is not None and previous_mode != next_mode:
                    score += probability * transfer_price * transfer_units
                    elapsed += transfer_time * transfer_units
                current = labels[target].get(next_mode)
                if current is None or (score, elapsed) < current[:2]:
                    labels[target][next_mode] = (score, elapsed, j, previous_mode, e)

    if not labels[destination]:
        return None
    last_mode = min(
        labels[destination],
        key=lambda m: labels[destination][m][0]
        + probability * late_price * max(0.0, labels[destination][m][1] - due)
    )
    score, elapsed = labels[destination][last_mode][:2]
    late_increment = late_price * (max(0.0, elapsed - due) - max(0.0, implementation - due))
    score += probability * (late_increment - lost_price * amount)

    path = []
    j, m = destination, last_mode
    while j != origin:
        _, _, parent, previous_mode, e = labels[j][m]
        path.append((parent, e))
        j, m = parent, previous_mode
    path.reverse()

    next_counts, transfers = {}, {}
    delta = late_increment - lost_price * amount
    previous_mode = None
    for j, e in path:
        old_count = _truck_count(current_volume[e], v[e])
        new_count = _truck_count(current_volume[e] + amount, v[e])
        next_counts[e] = new_count
        delta += amount * freight[e] + consolidation_price[e] * (
            _truck_count(amount, v[e]) - (new_count - old_count)
        )
        if previous_mode is not None and previous_mode != mode[e]:
            transfers[j] = transfer_units
            delta += transfer_price * transfer_units
        previous_mode = mode[e]
    return score, amount, path, transfers, elapsed, next_counts, probability * delta


def _initialize(
    model, context, topo, outgoing, head, mode, origins, demand, due, q, v,
    fixed, freight, consolidation_price, transfer_price, transfer_time, lost_price,
    late_price, budget, recovery_gain, recovery_fee, implementation_time,
):
    scenes = context["scenes"]
    destinations = context["destinations"]
    S, E, K = range(len(scenes)), range(len(q)), range(len(demand))
    empty_policy = tuple(() for s in S)
    best_policy, best_routes = empty_policy, {}
    best_fleet = [0] * len(E)
    best_delta = 0.0

    if topo is not None:
        rank = {j: i for i, j in enumerate(topo)}
        lengths = [rank[destinations[k]] - rank[origins[k]] for k in K]
        by_length = sorted(K, key=lambda k: (lengths[k], -demand[k], k))
        by_size = sorted(K, key=lambda k: (-demand[k], lengths[k], k))
        choices = []
        slots = int(budget // recovery_fee)
        for scene in scenes:
            candidates = []
            if scene["can_recover"]:
                candidates = sorted(
                    (e for e in E if q[e] > scene["base"][e]
                     or scene["hours"][e] > scene["recovered_hours"][e]),
                    key=lambda e: (-(q[e] - scene["base"][e]), -q[e], e),
                )[:slots]
            choices.append(candidates)
        plans = [empty_policy]
        if any(choices):
            plans.append(tuple(tuple(candidates) for candidates in choices))
            for i in range(min(3, max(len(candidates) for candidates in choices))):
                plan = tuple((candidates[i],) if i < len(candidates) else () for candidates in choices)
                if plan not in plans:
                    plans.append(plan)

        amount_options = []
        for r in demand:
            if r < 1:
                amount_options.append([])
            elif r <= 12:
                amount_options.append(sorted({r} | set(range(1, math.floor(r) + 1)), reverse=True))
            else:
                amount_options.append(sorted({
                    r, 1, math.floor(r / 4), math.floor(r / 2), math.floor(3 * r / 4)
                }, reverse=True))

        total_probability = sum(scene["probability"] for scene in scenes)
        if total_probability > 0:
            for plan in plans:
                selected_recovery = [set(plan[s]) for s in S]
                implementation = [implementation_time * len(plan[s]) for s in S]
                capacity = [
                    [scenes[s]["base"][e] + (recovery_gain[e] if e in selected_recovery[s] else 0)
                     for e in E] for s in S
                ]
                hours = [
                    [scenes[s]["recovered_hours"][e] if e in selected_recovery[s]
                     else scenes[s]["hours"][e] for e in E] for s in S
                ]
                policy_delta = sum(
                    scenes[s]["probability"] * (
                        recovery_fee * len(plan[s]) + late_price * sum(
                            max(0.0, implementation[s] - deadline) - max(0.0, -deadline)
                            for deadline in due
                        )
                    ) for s in S
                )

                for sequence, sharing in ((by_length, 1.0), (by_size, 1.0), (by_length, 0.5)):
                    trial_fleet = [0] * len(E)
                    current_volume = [[0.0] * len(E) for s in S]
                    routes = {}
                    delta = policy_delta
                    for k in sequence:
                        if lengths[k] <= 0 or not amount_options[k]:
                            continue
                        proposals = {}
                        for s in S:
                            probability = scenes[s]["probability"]
                            if probability <= 0:
                                continue
                            share = sharing * probability / total_probability
                            best = None
                            for amount in amount_options[k]:
                                candidate = _route(
                                    topo, outgoing, head, mode, origins[k], destinations[k],
                                    amount, due[k], capacity[s], hours[s], current_volume[s],
                                    trial_fleet, v, fixed, freight, consolidation_price,
                                    transfer_price, transfer_time, lost_price, late_price,
                                    probability, share, implementation[s],
                                )
                                if candidate is not None and (best is None or candidate[0] < best[0]):
                                    best = candidate
                            if best is not None:
                                proposals[s] = best

                        if not proposals:
                            continue
                        group_selected, best_increment, best_updates = (), 0.0, {}
                        groups = [tuple(proposals)] + [(s,) for s in proposals]
                        for group in groups:
                            updates, increment = {}, 0.0
                            for s in group:
                                proposal = proposals[s]
                                increment += proposal[6]
                                for e, count in proposal[5].items():
                                    updates[e] = max(updates.get(e, trial_fleet[e]), count)
                            increment += sum(
                                fixed[e] * (count - trial_fleet[e]) for e, count in updates.items()
                            )
                            if increment < best_increment - 1e-9:
                                group_selected, best_increment, best_updates = group, increment, updates
                        for s in group_selected:
                            proposal = proposals[s]
                            routes[s, k] = proposal
                            for _, e in proposal[2]:
                                current_volume[s][e] += proposal[1]
                        for e, count in best_updates.items():
                            trial_fleet[e] = count
                        delta += best_increment

                    if delta < best_delta:
                        best_delta, best_policy = delta, plan
                        best_routes, best_fleet = routes, trial_fleet

    variables = model.getVars()
    model.setAttr(GRB.Attr.Start, variables, [0.0] * len(variables))
    for e in E:
        context["fleet"][e].Start = best_fleet[e]

    for s in S:
        scene = scenes[s]
        recovered = set(best_policy[s])
        implementation = implementation_time * len(recovered)
        if scene["common_time"] is not None:
            scene["common_time"].Start = implementation
        for e in recovered:
            scene["recovery"][e].Start = 1
        volume, order_counts = [0.0] * len(E), [0] * len(E)
        for k in K:
            proposal = best_routes.get((s, k))
            if proposal is None:
                scene["unmet"][k].Start = 0.0 if origins[k] == destinations[k] else demand[k]
                scene["arrival"][k].Start = implementation
                scene["lateness"][k].Start = max(0.0, implementation - due[k])
                continue
            _, amount, path, transfers, elapsed, _, _ = proposal
            scene["unmet"][k].Start = demand[k] - amount
            scene["arrival"][k].Start = elapsed
            scene["lateness"][k].Start = max(0.0, elapsed - due[k])
            for j, count in transfers.items():
                scene["transfer"][k, j].Start = count
            for _, e in path:
                key = k, e
                count = _truck_count(amount, v[e])
                scene["x"][key].Start = amount
                scene["z"][key].Start = 1
                scene["order_vehicles"][key].Start = count
                volume[e] += amount
                order_counts[e] += count
                if e in recovered and key in scene["use_and_recover"]:
                    scene["use_and_recover"][key].Start = 1
        for e in E:
            total = min(best_fleet[e], order_counts[e], _truck_count(volume[e], v[e]))
            scene["total_vehicles"][e].Start = total
            scene["consolidation"][e].Start = order_counts[e] - total


def _integer_value(var):
    return int(round(var.X))


def extract_solution(model, context, data):
    nodes, destinations = context["nodes"], context["destinations"]
    E, K = range(context["arc_count"]), range(len(destinations))
    scenarios = []
    for s, scene in enumerate(context["scenes"]):
        flows = [[0.0] * len(E) for k in K]
        used = [[0] * len(E) for k in K]
        for (k, e), var in scene["x"].items():
            flows[k][e] = float(var.X)
            used[k][e] = _integer_value(scene["z"][k, e])
        scenarios.append({
            "scenario_index": s,
            "recovery": {str(e): _integer_value(scene["recovery"][e]) for e in E},
            "flows": flows,
            "unmet": [float(scene["unmet"][k].X) for k in K],
            "total_vehicles": [_integer_value(scene["total_vehicles"][e]) for e in E],
            "order_vehicles": [
                [_integer_value(scene["order_vehicles"][k, e]) for e in E] for k in K
            ],
            "consolidation": [_integer_value(scene["consolidation"][e]) for e in E],
            "arc_used": used,
            "transfers": [
                {node: _integer_value(scene["transfer"][k, j])
                 for j, node in enumerate(nodes) if j != destinations[k]}
                for k in K
            ],
            "arrival": [float(scene["arrival"][k].X) for k in K],
            "lateness": [float(scene["lateness"][k].X) for k in K],
            "budget_spend": float(scene["spend"].getValue()),
            "scenario_cost": float(scene["cost"].getValue()),
        })
    objective_value = float(model.ObjVal)
    return {
        "decisions": {
            "first_stage_cost": float(context["first_stage_cost"].getValue()),
            "fleet": [_integer_value(context["fleet"][e]) for e in E],
            "objective": objective_value,
            "preparedness": {str(e): _integer_value(context["prep"][e]) for e in E},
            "scenario_solutions": scenarios,
        },
        "objective_value": objective_value,
    }