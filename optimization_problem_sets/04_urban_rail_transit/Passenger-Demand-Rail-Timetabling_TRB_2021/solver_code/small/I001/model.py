from fractions import Fraction


def _ceil_load(fraction, count):
    return (fraction.numerator * count + fraction.denominator - 1) // fraction.denominator


def _zero_transfer(data):
    for arc in data["transfers"]:
        source, visit = arc["from_line"], arc["from_station"]
        ratio = Fraction(str(arc["ratio"]))
        for scenario in data["scenarios"]:
            alpha = Fraction(str(scenario["alighting"][source][visit]))
            maximum = _ceil_load(alpha, data["lines"][source]["capacity"])
            if ratio * maximum >= 1:
                raise ValueError("The assigned-instance zero-transfer reduction does not apply")


def build_model(data):
    import gurobipy as gp
    from gurobipy import GRB

    _zero_transfer(data)
    model = gp.Model("common_timetable")
    horizon = data["intervals"]
    times = range(1, horizon + 1)
    lines = data["lines"]
    chosen = model.addVars(range(len(lines)), times, vtype=GRB.BINARY, name="departure")
    boarding = {}
    objective = gp.LinExpr()
    tau, penalty = data["tau"], data["epsilon"]

    for line_idx, line in enumerate(lines):
        low, high = line["min_headway"], line["max_headway"]
        sink = horizon + 1
        links = [(0, after) for after in times if low <= after <= high]
        links += [(before, after) for before in times for after in times
                  if low <= after - before <= high]
        links += [(when, sink) for when in times]
        if line["min_services"] == 0:
            links.append((0, sink))
        path = model.addVars(links, ub=1, name=f"path_{line_idx}")
        model.addConstr(path.sum(0, "*") == 1)
        for when in times:
            model.addConstr(path.sum("*", when) == chosen[line_idx, when])
            model.addConstr(path.sum(when, "*") == chosen[line_idx, when])
        services = chosen.sum(line_idx, "*")
        model.addConstr(services >= line["min_services"])
        model.addConstr(services <= line["max_services"])
        objective += line["service_cost"] * services

        cap = line["capacity"]
        last = len(line["offset"]) - 1
        for scenario_idx, scenario in enumerate(data["scenarios"]):
            weight = data["mu"] * scenario["probability"]
            arrivals = scenario["arrivals"][line_idx]
            ratios = [Fraction(str(raw)) for raw in scenario["alighting"][line_idx]]
            if any(arrivals[last]) or ratios[last] != 1:
                raise ValueError("Last visit must have no arrivals and full alighting")
            cumulative_external = [0] * last
            cumulative_boarding = [gp.LinExpr() for _ in range(last)]
            objective += weight * tau * sum(map(sum, arrivals)) / 2
            for when in times:
                previous_load = 0
                for visit in range(last):
                    cumulative_external[visit] += arrivals[visit][when - 1]
                    bound = min(cap, cumulative_external[visit])
                    index = scenario_idx, line_idx, when, visit
                    boarded = model.addVar(vtype=GRB.INTEGER, ub=bound, name=f"board{index}")
                    boarding[index] = boarded
                    alighted = 0
                    if visit > 0:
                        ratio = ratios[visit]
                        alighted = model.addVar(vtype=GRB.INTEGER, ub=_ceil_load(ratio, cap),
                                               name=f"alight{index}")
                        residue = ratio.denominator * alighted - ratio.numerator * previous_load
                        model.addConstr(residue >= 0)
                        model.addConstr(residue <= ratio.denominator - 1)
                        model.addConstr(alighted <= previous_load)
                    previous_load = previous_load - alighted + boarded
                    model.addConstr(previous_load <= cap * chosen[line_idx, when])
                    if bound < cap and visit == 0:
                        model.addConstr(boarded <= bound * chosen[line_idx, when])
                    cumulative_boarding[visit] += boarded
                    queue = cumulative_external[visit] - cumulative_boarding[visit]
                    model.addConstr(queue >= 0)
                    objective += weight * (tau if when < horizon else penalty) * queue

    model.setObjective(objective, GRB.MINIMIZE)
    return model, (chosen, boarding)


def _replay(data, departures, boarding, scenario):
    lines = data["lines"]
    horizon = data["intervals"]
    external = scenario["arrivals"]
    queues = [[0] * len(line["offset"]) for line in lines]
    train_load = [[0] * len(times) for times in departures]
    alighting = [[[0 for visit in line["offset"]] for _ in departures[line_idx]]
                 for line_idx, line in enumerate(lines)]
    after_load = [[row[:] for row in records] for records in alighting]
    samples = [[[0] * horizon for visit in line["offset"]] for line in lines]
    ratios = [[Fraction(str(alpha)) for alpha in row] for row in scenario["alighting"]]
    transfer_events, transfer_counts, events = [], [], []

    for arc_idx, arc in enumerate(data["transfers"]):
        source, origin = arc["from_line"], arc["from_station"]
        target, destination = arc["to_line"], arc["to_station"]
        walk_delta = lines[source]["offset"][origin] - lines[source]["dwell"][origin] + arc["walk"]
        transfer_counts.append([0] * len(departures[source]))
        for trip_idx, when in enumerate(departures[source]):
            absolute = when + walk_delta
            transfer_events.append({"transfer_index": arc_idx, "train_index": trip_idx,
                                    "normalized_time": absolute - lines[target]["offset"][destination],
                                    "absolute_time": absolute})
            events.append((absolute, 2, target, destination, trip_idx))

    for line_idx, line in enumerate(lines):
        times = departures[line_idx]
        gaps = [after - before for before, after in zip([0] + times, times)]
        if (not line["min_services"] <= len(times) <= line["max_services"] or
                any(not line["min_headway"] <= gap <= line["max_headway"] for gap in gaps) or
                any(not 1 <= when <= horizon for when in times)):
            raise ValueError("Invalid departure schedule")
        for visit, offset in enumerate(line["offset"]):
            for when in range(1, horizon + 1):
                events.append((when + offset, 1, line_idx, visit, when - 1))
                events.append((when + offset, 4, line_idx, visit, when - 1))
            for trip_idx, when in enumerate(times):
                events.append((when + offset - line["dwell"][visit], 0, line_idx, visit, trip_idx))
                events.append((when + offset, 3, line_idx, visit, trip_idx))

    entered = exited = queued = onboard = 0
    for _, phase, line_idx, visit, position in sorted(events):
        if phase == 0:
            old = train_load[line_idx][position]
            count = _ceil_load(ratios[line_idx][visit], old)
            if not 0 <= count <= old <= lines[line_idx]["capacity"]:
                raise ValueError("Invalid load or alighting")
            train_load[line_idx][position] -= count
            alighting[line_idx][position][visit] = count
            exited += count
            onboard -= count
        elif phase == 1:
            count = external[line_idx][visit][position]
            queues[line_idx][visit] += count
            entered += count
            queued += count
        elif phase == 3:
            count = boarding[line_idx][position][visit]
            if not 0 <= count <= queues[line_idx][visit]:
                raise ValueError("Boarding exceeds queue")
            queues[line_idx][visit] -= count
            train_load[line_idx][position] += count
            after_load[line_idx][position][visit] = train_load[line_idx][position]
            if train_load[line_idx][position] > lines[line_idx]["capacity"]:
                raise ValueError("Train capacity exceeded")
            queued -= count
            onboard += count
        elif phase == 4:
            samples[line_idx][visit][position] = queues[line_idx][visit]
        if entered != queued + onboard + exited:
            raise ValueError("Passenger conservation failed")

    end = sum(series[-1] for line in samples for series in line)
    late = queued - end
    if onboard != 0 or late != 0:
        raise ValueError("Inconsistent final state for the zero-transfer instance")
    pwt = (data["tau"] * (entered / 2 + sum(sum(series[:-1]) for line in samples for series in line))
           + data["epsilon"] * (end + late))
    return {"id": scenario["id"], "scenario_id": scenario["id"], "boarding": boarding,
            "boardings": boarding, "alighting": alighting, "train_loads": after_load,
            "transfer_events": transfer_events, "transfer_counts": transfer_counts,
            "sampled_queues": samples, "final_queues": queues, "end_waiting": end,
            "late_transfer_waiting": late, "penalized_waiting_minutes": pwt}


def extract_solution(model, ctx, data):
    chosen, boarding = ctx
    times = range(1, data["intervals"] + 1)
    departures = [[when for when in times if chosen[line_idx, when].X > 0.5]
                  for line_idx in range(len(data["lines"]))]
    records = []
    for scenario_idx, scenario in enumerate(data["scenarios"]):
        plan = []
        for line_idx, line in enumerate(data["lines"]):
            last = len(line["offset"]) - 1
            plan.append([[round(boarding[scenario_idx, line_idx, when, visit].X)
                          for visit in range(last)] + [0] for when in departures[line_idx]])
        records.append(_replay(data, departures, plan, scenario))
    service = sum(line["service_cost"] * len(deps) for line, deps in zip(data["lines"], departures))
    expected = sum(scenario["probability"] * plan["penalized_waiting_minutes"]
                   for scenario, plan in zip(data["scenarios"], records))
    return {"departure_indices": departures, "scenarios": records, "service_cost": service,
            "expected_penalized_waiting_minutes": expected,
            "objective_value": service + data["mu"] * expected}
