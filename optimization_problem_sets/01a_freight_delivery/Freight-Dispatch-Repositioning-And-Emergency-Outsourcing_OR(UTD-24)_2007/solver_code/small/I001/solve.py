"""
Fleet cargo dispatch with empty repositioning (P0449).

Sequential policy evaluation over a finite horizon.  For every period the
operator picks the integer numbers of vehicles moved on each (origin,
destination, mode) lane so that

  * every vehicle available at an origin at the start of the period is moved
    (possibly to the same location), using any mode,
  * the next-period state at a destination equals the arrivals at that
    destination,
  * a loaded move may not exceed the observed cargo realisation, while empty
    repositioning (mode 0) is unbounded (only the fleet size limits it),
  * the continuation estimate of the next state is reproduced by using
    convex piecewise-linear unit segments (non-decreasing slopes given
    exogenously for period t+1, or the terminal slopes in the last period).

Because the next state is a deterministic function of the period's moves and
the continuation cost is a fixed function of that next state, the horizon
problem is an exact chain: minimising the sum of the per-period objectives
over the whole chain decomposes (by forward induction) into the period by
period minimisation the statement prescribes.
"""

import math

import gurobipy as gp
from gurobipy import GRB

_POS_INF_TOKENS = {"+infinity", "infinity", "+inf", "inf", "infinity "}
_NEG_INF_TOKENS = {"-infinity", "-inf"}


def _to_number(value):
    """Convert a JSON scalar (number or '+infinity' style string) to float."""
    if isinstance(value, str):
        token = value.strip().lower()
        if token in _POS_INF_TOKENS:
            return math.inf
        if token in _NEG_INF_TOKENS:
            return -math.inf
        return float(token)
    return float(value)


def _to_capacity(value, fleet):
    """Observed cargo availability for a lane; +inf means fleet-bounded only."""
    cap = _to_number(value)
    if math.isinf(cap):
        return fleet
    if cap < 0:
        return 0
    return int(cap)


def _rnd(x):
    return round(float(x), 6)


def _read_inputs(data):
    fleet = int(data["fleet_size"])
    horizon = int(data["horizon"])
    locations = list(data["locations"])
    n_loc = len(locations)
    n_load = int(data["load_type_count"])
    modes = list(range(n_load + 1))          # 0 = empty repositioning
    costs = data["dispatch_costs"]           # [T][I][I][L+1]
    loads = data["load_realizations"]        # [T][I][I][L+1]
    initial = [int(v) for v in data["initial_state"]]
    policy = data.get("policy") or {}
    cont = list(policy.get("continuation_slopes") or [])
    terminal = list(policy.get("terminal_slopes") or [])

    # slope tables actually used by each period: period p (1-based) uses
    # tilde v_{j,p+1}(q); the last period uses the terminal slopes.
    slopes = []
    for t in range(horizon):
        if t < len(cont):
            slopes.append(cont[t])
        else:
            slopes.append(terminal)
    return {
        "fleet": fleet,
        "horizon": horizon,
        "locations": locations,
        "n_loc": n_loc,
        "modes": modes,
        "costs": costs,
        "loads": loads,
        "initial": initial,
        "slopes": slopes,
    }


def build_model(data):
    meta = _read_inputs(data)
    fleet = meta["fleet"]
    horizon = meta["horizon"]
    locations = meta["locations"]
    n_loc = meta["n_loc"]
    modes = meta["modes"]
    costs = meta["costs"]
    loads = meta["loads"]
    initial = meta["initial"]
    slopes = meta["slopes"]

    model = gp.Model("fleet_cargo_dispatch")

    # ---------------------------------------------------------------- moves
    # x[i,j,l,t]: integer number of vehicles moved i -> j with mode l in
    # period t+1.  A mode/period with an infinite unit cost is left out of the
    # model entirely: with the convention 0 * inf = 0 its quantity stays zero
    # (mode 0 is always finite, so feasibility is never affected).
    x = {}
    for t in range(horizon):
        for i in range(n_loc):
            for j in range(n_loc):
                for l in modes:
                    unit = _to_number(costs[t][i][j][l])
                    if math.isinf(unit):
                        continue
                    cap = min(_to_capacity(loads[t][i][j][l], fleet), fleet)
                    x[(t, i, j, l)] = model.addVar(
                        lb=0.0,
                        ub=float(cap),
                        vtype=GRB.INTEGER,
                        name="x_%s_%s_l%d_t%d" % (locations[i], locations[j], l, t + 1),
                    )

    # --------------------------------------------------------- next states
    # r[t][j]: number of vehicles at j at the beginning of period t+2.
    r = {}
    for t in range(horizon):
        for j in range(n_loc):
            r[(t, j)] = model.addVar(
                lb=0.0,
                ub=float(fleet),
                vtype=GRB.INTEGER,
                name="r_%s_t%d" % (locations[j], t + 2),
            )

    # ------------------------------------------- continuation unit segments
    # z[t][j][q]: use (0/1) of segment q of the continuation component of j
    # for the state that enters period t+2.
    z = {}
    for t in range(horizon):
        for j in range(n_loc):
            for q in range(1, fleet + 1):
                z[(t, j, q)] = model.addVar(
                    lb=0.0,
                    ub=1.0,
                    vtype=GRB.INTEGER,
                    name="z_%s_q%d_t%d" % (locations[j], q, t + 2),
                )

    model.update()

    # ------------------------------------------------------- constraints
    for t in range(horizon):
        # every available vehicle of the origin must be moved
        for i in range(n_loc):
            lhs = gp.LinExpr()
            for j in range(n_loc):
                for l in modes:
                    var = x.get((t, i, j, l))
                    if var is not None:
                        lhs += var
            rhs = initial[i] if t == 0 else r[(t - 1, i)]
            model.addConstr(lhs == rhs,
                            name="origin_%s_t%d" % (locations[i], t + 1))

        # next state equals the arrivals
        for j in range(n_loc):
            lhs = gp.LinExpr()
            for i in range(n_loc):
                for l in modes:
                    var = x.get((t, i, j, l))
                    if var is not None:
                        lhs += var
            model.addConstr(lhs == r[(t, j)],
                            name="arrival_%s_t%d" % (locations[j], t + 2))

        # segment usage reproduces the next state exactly
        if fleet > 0:
            for j in range(n_loc):
                lhs = gp.LinExpr()
                for q in range(1, fleet + 1):
                    lhs += z[(t, j, q)]
                model.addConstr(lhs == r[(t, j)],
                                name="segments_%s_t%d" % (locations[j], t + 2))

    # ---------------------------------------------------------- objective
    obj = gp.LinExpr()
    for (t, i, j, l), var in x.items():
        obj += _to_number(costs[t][i][j][l]) * var
    for (t, j, q), var in z.items():
        obj += float(slopes[t][j][q - 1]) * var
    model.setObjective(obj, GRB.MINIMIZE)
    model.update()

    context = {
        "fleet": fleet,
        "horizon": horizon,
        "locations": locations,
        "n_loc": n_loc,
        "modes": modes,
        "costs": costs,
        "loads": loads,
        "initial": initial,
        "slopes": slopes,
        "x": x,
        "r": r,
        "z": z,
    }
    return model, context


def extract_solution(model, context, data):
    fleet = context["fleet"]
    horizon = context["horizon"]
    locations = context["locations"]
    n_loc = context["n_loc"]
    modes = context["modes"]
    costs = context["costs"]
    initial = context["initial"]
    slopes = context["slopes"]
    x = context["x"]
    r = context["r"]
    z = context["z"]

    # vehicle states along the realised trajectory
    states = {"1": [int(v) for v in initial]}
    for t in range(horizon):
        states[str(t + 2)] = [int(round(r[(t, j)].X)) for j in range(n_loc)]

    dispatch = {}
    segment_usage = {}
    period_records = []
    total_dispatch_cost = 0.0
    total_continuation_cost = 0.0

    for t in range(horizon):
        pkey = str(t + 1)
        dispatch[pkey] = {}
        immediate = 0.0
        for i in range(n_loc):
            dispatch[pkey][locations[i]] = {}
            for j in range(n_loc):
                dispatch[pkey][locations[i]][locations[j]] = {}
                for l in modes:
                    var = x.get((t, i, j, l))
                    qty = int(round(var.X)) if var is not None else 0
                    dispatch[pkey][locations[i]][locations[j]][str(l)] = qty
                    if qty:
                        immediate += qty * _to_number(costs[t][i][j][l])

        continuation = 0.0
        segment_usage[pkey] = {}
        for j in range(n_loc):
            used = []
            for q in range(1, fleet + 1):
                var = z.get((t, j, q))
                if var is not None and var.X > 0.5:
                    used.append(q)
                    continuation += float(slopes[t][j][q - 1])
            segment_usage[pkey][locations[j]] = used

        total_dispatch_cost += immediate
        total_continuation_cost += continuation
        period_records.append({
            "period": t + 1,
            "dispatch_cost": _rnd(immediate),
            "continuation_cost": _rnd(continuation),
            "objective": _rnd(immediate + continuation),
            "state_in": states[str(t + 1)],
            "state_out": states[str(t + 2)],
        })

    mode_legend = {"0": "empty_repositioning"}
    for l in modes:
        if l > 0:
            mode_legend[str(l)] = "loaded_cargo_type_%d" % l

    result = {
        "objective_value": _rnd(model.ObjVal),
        "total_dispatch_cost": _rnd(total_dispatch_cost),
        "actual_cumulative_cost": _rnd(total_dispatch_cost),
        "total_continuation_cost": _rnd(total_continuation_cost),
        "fleet_size": fleet,
        "horizon": horizon,
        "locations": locations,
        "mode_legend": mode_legend,
        "initial_state": [int(v) for v in initial],
        "state": states,
        "dispatch": dispatch,
        "continuation_segment_usage": segment_usage,
        "periods": period_records,
    }
    return result
