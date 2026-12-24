def _timetable_arrays(data):
    import numpy as np

    run_base = np.asarray(data["run_plan"], dtype=float) + data["run_disturbance"]
    dwell_base = np.asarray(data["dwell_plan"], dtype=float) + data["dwell_disturbance"]
    rate = np.asarray(data["arrival_rates"], dtype=float)
    alight_rate = np.asarray(data["alighting_rates"], dtype=float)
    arrivals = np.asarray(data["initial_arrivals"], dtype=float)
    historical = np.asarray(data["previous_departures"], dtype=float)
    return run_base, dwell_base, rate, alight_rate, arrivals, historical


def build_model(data):
    import gurobipy as gp
    import numpy as np

    run_base, dwell_base, rate, alight_rate, first_arrival, historical = _timetable_arrays(data)
    num_pos, num_trains = dwell_base.shape
    num_run = run_base.size
    num_decisions = num_run + dwell_base.size
    run_lower = np.maximum(run_base - 30, 0)
    run_upper = run_base + 30
    run_lower[4] = np.maximum(run_lower[4], 300)
    run_upper[4] = np.minimum(run_upper[4], 600)
    dwell_lower = np.maximum(dwell_base - 15, data["min_dwell"])
    dwell_upper = dwell_base + 15

    def prepend_zero_row(values):
        return np.concatenate((np.zeros_like(values[:1]), values), axis=0)

    earliest = first_arrival + np.cumsum(dwell_lower + prepend_zero_row(run_lower), axis=0)
    latest = first_arrival + np.cumsum(dwell_upper + prepend_zero_row(run_upper), axis=0)
    headway_upper = latest - np.column_stack((historical, earliest[:, :-1]))
    headway_upper = np.minimum(
        headway_upper,
        latest - historical[:, None] - data["min_headway"] * np.arange(num_trains),
    )
    demand_upper = rate * headway_upper
    onboard_upper = demand_upper.copy()
    for pos in range(1, num_pos):
        onboard_upper[pos] += (1 - alight_rate[pos]) * onboard_upper[pos - 1]
    if np.max(onboard_upper) >= data["capacity"]:
        raise ValueError("Instance bounds do not certify the all-board regime")

    maximum_mass = data["empty_mass_tonnes"] + data["passenger_mass_tonnes"] * data["capacity"]
    max_traction_coefficient = max(max(row["traction_kwh_per_tonne"]) for row in data["running_levels"])
    if num_trains * maximum_mass * max_traction_coefficient > (
        data["initial_storage_kwh"] * data["discharge_efficiency"]
    ):
        raise ValueError("Initial energy bound does not certify full traction coverage")

    identity = np.eye(num_decisions)
    run_linear = identity[:num_run].reshape(run_base.shape + (num_decisions,))
    dwell_linear = identity[num_run:].reshape(dwell_base.shape + (num_decisions,))

    def time_coefficients(run, dwell, initial):
        departure = initial + np.cumsum(dwell + prepend_zero_row(run), axis=0)
        return departure - dwell, departure

    arr_c, dep_c = time_coefficients(run_base, dwell_base, first_arrival)
    arr_l, dep_l = time_coefficients(run_linear, dwell_linear, 0)
    hw_c = dep_c.copy()
    hw_c[:, 0] -= historical
    hw_c[:, 1:] -= dep_c[:, :-1]
    hw_l = dep_l.copy()
    hw_l[:, 1:] -= dep_l[:, :-1]

    def onboard_coefficients(board):
        onboard = board.copy()
        for pos in range(1, num_pos):
            multiplier = 1 - alight_rate[pos]
            if board.ndim == 3:
                multiplier = multiplier[:, None]
            onboard[pos] += multiplier * onboard[pos - 1]
        return onboard

    board_c = rate * hw_c
    board_l = rate[..., None] * hw_l
    load_c, load_l = onboard_coefficients(board_c), onboard_coefficients(board_l)
    alight_c = alight_rate * prepend_zero_row(load_c[:-1])
    alight_l = alight_rate[..., None] * prepend_zero_row(load_l[:-1])

    model = gp.Model("metro_timetable")
    lower = np.concatenate(((run_lower - run_base).ravel(), (dwell_lower - dwell_base).ravel()))
    upper = np.concatenate(((run_upper - run_base).ravel(), (dwell_upper - dwell_base).ravel()))
    adjustment = model.addMVar(num_decisions, lb=lower, ub=upper, name="adjustment")
    head_minimum = np.full(dwell_base.shape, data["min_headway"], dtype=float)
    head_minimum[:, 0] = 0
    model.addConstr(hw_l.reshape(-1, num_decisions) @ adjustment >= (head_minimum - hw_c).ravel(),
                    name="headway")

    service = data["boarding_seconds_per_passenger"]
    dwell_margin_linear = dwell_linear - service * (board_l + alight_l)
    dwell_margin_constant = dwell_base - data["door_seconds"] - service * (board_c + alight_c)
    model.addConstr(dwell_margin_linear.reshape(-1, num_decisions) @ adjustment >= -dwell_margin_constant.ravel(),
                    name="passenger_service")

    dep_weight, head_weight, wait_weight, _, energy_weight, adjustment_weight = data["weights"]
    quadratic = adjustment_weight * identity
    linear = np.zeros(num_decisions)
    constant = 0.0

    def add_product(left_c, left_l, right_c, right_l, weight):
        nonlocal constant
        weight = np.broadcast_to(weight, left_c.shape).ravel()
        left_c, right_c = left_c.ravel(), right_c.ravel()
        left_l = left_l.reshape(-1, num_decisions)
        right_l = right_l.reshape(-1, num_decisions)
        quadratic[:] += left_l.T @ (weight[:, None] * right_l)
        linear[:] += left_l.T @ (weight * right_c) + right_l.T @ (weight * left_c)
        constant += (weight * left_c) @ right_c

    dep_delta = dep_c - data["departure_plan"]
    head_delta = hw_c[:, 1:] - data["planned_headway"]
    add_product(dep_delta, dep_l, dep_delta, dep_l, dep_weight)
    add_product(head_delta, hw_l[:, 1:], head_delta, hw_l[:, 1:], head_weight)
    add_product(hw_c, hw_l, hw_c, hw_l, 0.5 * wait_weight * rate)
    passenger_power = data["passenger_auxiliary_kw"]
    power_c = data["auxiliary_kw"] + passenger_power * load_c[:-1]
    power_l = passenger_power * load_l[:-1]
    add_product(power_c, power_l, np.diff(arr_c, axis=0), np.diff(arr_l, axis=0), energy_weight / 3600)
    quadratic = (quadratic + quadratic.T) * 0.5
    np.linalg.cholesky(quadratic)
    model.setObjective(adjustment @ quadratic @ adjustment + linear @ adjustment + constant, gp.GRB.MINIMIZE)
    return model, adjustment


def _objective_components(data, answer):
    import numpy as np

    dep_weight, head_weight, wait_weight, left_weight, energy_weight, adjustment_weight = data["weights"]
    departures = np.asarray(answer["departure"])
    headway = np.asarray(answer["headway"])
    prior_left = np.column_stack((np.zeros(len(headway)), np.asarray(answer["left_behind"])[:, :-1]))
    timetable = dep_weight * np.square(departures - data["departure_plan"]).sum()
    timetable += head_weight * np.square(headway[:, 1:] - data["planned_headway"]).sum()
    waiting = (0.5 * wait_weight * np.asarray(data["arrival_rates"]) * headway**2
               + left_weight * prior_left * headway).sum()
    energy = energy_weight * (np.asarray(answer["traction"]) + np.asarray(answer["auxiliary"])
                              - np.asarray(answer["immediate_in"]) - np.asarray(answer["storage_taken"])).sum()
    adjustment = adjustment_weight * (np.square(answer["run_adjustment"]).sum()
                                      + np.square(answer["dwell_adjustment"]).sum())
    return dict(timetable=float(timetable), waiting=float(waiting), energy=float(energy), adjustment=float(adjustment))


def solution_value(data, answer):
    return sum(_objective_components(data, answer).values())


def extract_solution(model, ctx, data):
    import numpy as np
    from bisect import bisect_right

    run_base, dwell_base, rate, alight_rate, first_arrival, historical = _timetable_arrays(data)
    run_adjustment = ctx.X[:run_base.size].reshape(run_base.shape)
    dwell_adjustment = ctx.X[run_base.size:].reshape(dwell_base.shape)
    run = run_base + run_adjustment
    dwell = dwell_base + dwell_adjustment
    num_pos, num_trains = dwell.shape
    arrivals, departures, headway = (np.zeros_like(dwell) for _ in range(3))
    alighting, waiting, boarding, left, onboard = (np.zeros_like(dwell) for _ in range(5))
    traction, braking, acceleration, deceleration, auxiliary = (np.zeros_like(dwell) for _ in range(5))
    levels = np.zeros(run.shape, dtype=int)

    for pos in range(num_pos):
        arrivals[pos] = first_arrival if pos == 0 else departures[pos - 1] + run[pos - 1]
        departures[pos] = arrivals[pos] + dwell[pos]
        headway[pos] = departures[pos] - np.concatenate(([historical[pos]], departures[pos, :-1]))
        for train in range(num_trains):
            prior_onboard = 0 if pos == 0 else onboard[pos - 1, train]
            prior_left = 0 if train == 0 else left[pos, train - 1]
            alighting[pos, train] = alight_rate[pos, train] * prior_onboard
            waiting[pos, train] = rate[pos, train] * headway[pos, train] + prior_left
            boarding[pos, train] = min(waiting[pos, train], data["capacity"] - prior_onboard + alighting[pos, train])
            onboard[pos, train] = prior_onboard + boarding[pos, train] - alighting[pos, train]
            left[pos, train] = waiting[pos, train] - boarding[pos, train]
            if pos < num_pos - 1:
                table = data["running_levels"][pos]
                level = bisect_right(table["lower_time"], run[pos, train]) - 1
                if level < 0:
                    raise ValueError("A running time is below every level start")
                levels[pos, train] = level
                mass = data["empty_mass_tonnes"] + data["passenger_mass_tonnes"] * onboard[pos, train]
                traction[pos, train] = mass * table["traction_kwh_per_tonne"][level]
                braking[pos + 1, train] = mass * table["braking_kwh_per_tonne"][level]
                acceleration[pos, train] = table["acceleration_seconds"][level]
                deceleration[pos + 1, train] = table["deceleration_seconds"][level]
            if pos > 0:
                power = data["auxiliary_kw"] + data["passenger_auxiliary_kw"] * prior_onboard
                auxiliary[pos, train] = power * (arrivals[pos, train] - arrivals[pos - 1, train]) / 3600

    overlaps = np.zeros((num_pos, num_trains, num_trains))
    for pos in range(num_pos):
        opposite = num_pos - 1 - pos
        for braking_train in range(num_trains):
            brake_end = arrivals[pos, braking_train]
            brake_start = brake_end - deceleration[pos, braking_train]
            traction_start = departures[opposite]
            traction_end = traction_start + acceleration[opposite]
            overlaps[pos, braking_train] = np.maximum(
                0, np.minimum(brake_end, traction_end) - np.maximum(brake_start, traction_start))

    immediate = np.zeros_like(dwell)
    before, after_charge, after_discharge, saved, taken = (np.zeros_like(dwell) for _ in range(5))
    capacity = data["storage_capacity_kwh"]
    charge_eff, discharge_eff = data["charge_efficiency"], data["discharge_efficiency"]
    for pos in range(num_pos):
        state = data["initial_storage_kwh"]
        for train in range(num_trains):
            before[pos, train] = state
            saved[pos, train] = min(charge_eff * braking[pos, train], capacity - state)
            after_charge[pos, train] = state + saved[pos, train]
            taken[pos, train] = min(discharge_eff * after_charge[pos, train], traction[pos, train])
            state = after_charge[pos, train] - taken[pos, train] / discharge_eff
            after_discharge[pos, train] = state

    answer = {name: values.tolist() for name, values in dict(
        alighting=alighting, arrival=arrivals, auxiliary=auxiliary, boarding=boarding,
        brake_traction_overlaps=overlaps, braking=braking, departure=departures,
        dwell=dwell, dwell_adjustment=dwell_adjustment, headway=headway,
        immediate_in=immediate, immediate_out=immediate, left_behind=left,
        levels=levels, onboard=onboard, run=run, run_adjustment=run_adjustment,
        storage_after_charge=after_charge, storage_after_discharge=after_discharge,
        storage_before=before, storage_saved=saved, storage_taken=taken,
        traction=traction, waiting_before=waiting,
    ).items()}
    answer["objective_components"] = _objective_components(data, answer)
    answer["objective_value"] = sum(answer["objective_components"].values())
    return answer
