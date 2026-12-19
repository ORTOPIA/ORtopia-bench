"""Four-hour, full-state bus simulation for the scaled two-vehicle examples.

Equations (1)-(29) and the event conventions follow the adjudicated paper 03
implementation. Costs are operating waiting, operating alighting delay,
standby deadhead, retiree operation and retiree alighting delay, in the input
monetary units. Full retirement charges for the last commitments are included.
"""
import math

import numpy as np


COST_NAMES = (
    "operating_waiting", "operating_alighting_delay", "standby_deadhead",
    "retired_operation", "retired_alighting_delay",
)


def configuration(instance):
    """Translate one scaled physical input and document the missing experimental data."""
    d = instance
    if (d["target_buses"], d["scheduled_reference_buses"], d["standby_count"]) != (1, 1, 1):
        raise ValueError("Expected two in-service vehicles and one standby")
    L = float(d["route_metres"])
    E = float(d["cruise_metres_per_step"])
    lam = float(d["arrivals_per_metre_step"])
    B = float(d["boarding_steps"])
    A = float(d["alighting_steps"])
    delta = int(d["epoch_steps"])
    H = L / 2
    V = E * (1 - lam * B * H)
    f = (V / H) * (2 - V / H)
    steps = 4 * 60 * 60 // 10
    if not (delta > 0 and steps % delta == 0 and 0 < E*(1-lam*B*L) <= V <= E < H):
        raise ValueError("Invalid original-motion domain or experiment interval")
    offset = d["initial_target_deviation_grid"] * d["max_abs_deviation_metres"] / d["grid_radius"]
    if not 0 <= offset < H:
        raise ValueError("Initial positions do not preserve service order")
    if list(d["shock_probabilities_eighths"]) != [1, 2, 2, 2, 1]:
        raise ValueError("Unsupported epoch shock specification")
    # The registered finite instance specifies an epoch spacing shock, not
    # per-vehicle Gaussian noise. For two independent buses the relative
    # position innovation over Delta steps has variance 2*Delta*sigma**2.
    big, small = d["large_shock_metres"], d["small_shock_metres"]
    variance = (2 * big**2 + 4 * small**2) / (8 * 2 * delta)
    if variance <= 0:
        raise ValueError("Expected nondegenerate Gaussian innovations")
    eq = lam * H / f
    return {
        "L": L, "E": E, "A": A, "B": B, "lambda": lam,
        "mu": float(d["passenger_cost"]), "c_M": float(d["agency_cost"]),
        "N": 2, "M": 1, "Delta": delta, "sigma": math.sqrt(variance),
        "steps": steps, "epochs": steps // delta, "step_seconds": 10,
        "derived": {"S": H, "V": V, "f": f, "O_eq": eq,
                    "schedule": {"initial": [H, 0.0], "increment": V},
                    "deadheading": {"length": L},
                    "disturbance_law": {"family": "normal", "mean": 0.0, "variance": variance,
                                        "independent_across_buses": True, "independent_across_steps": True}},
        "initial_state": {"epsilon": [offset, 0.0], "O": [eq, eq], "tau_R": [0.0], "y_R": [0.0]},
        "experiment_conventions": [
            "Ten-second physical steps from the paper; the four-hour evaluation retains the instance's decision interval.",
            "Per-bus Gaussian variance matches the input epoch shock variance in the relative position of the two independently disturbed vehicles.",
            "Both operating vehicles move stochastically. Initial service 0 has the recorded delay; service 1 starts on schedule. Both start with Eq.(5) equilibrium load, standby available at the terminus.",
            "Decide at the start of each epoch, insert at the end. Shortest deadhead to the scheduled end-position must fit the lead time. Equation (23) gives idle position zero on an unassigned epoch.",
            "Operating cost rates are left-endpoint step sums. For replacements use outgoing end-state, empty incoming bus, retirement delay at retirement time, stop and discharge at half-loop crossing, with fractional last step per Eq.(14).",
        ],
    }


def make_noise(config, seed, paths):
    if paths < 1:
        raise ValueError("At least one path is required")
    rng = np.random.Generator(np.random.PCG64(seed))
    return rng.standard_normal((config["steps"], paths, 2)) * config["sigma"]


def ordered(y, loads, period):
    """Relabel two service ranks and carry their loads across a pass or wrap.

    Preserve both circular positions and total lift. This two-bus form agrees
    with the multi-vehicle stable cyclic ordering in the independent checker.
    """
    reversed_order = y[:, 0] < y[:, 1]
    if np.any(reversed_order):
        y[reversed_order] = y[reversed_order, ::-1]
        loads[reversed_order] = loads[reversed_order, ::-1]
    far = y[:, 0] - y[:, 1] > period
    if np.any(far):
        source = y[far]
        remainder = source % period
        winding = np.floor(source / period).astype(np.int64).sum(axis=1)
        odd = winding % 2
        swap = (remainder[:, 0] < remainder[:, 1]) != (odd == 1)
        remainder[swap] = remainder[swap, ::-1]
        reordered = loads[far].copy()
        reordered[swap] = reordered[swap, ::-1]
        quotient = winding // 2
        y[far] = remainder + np.column_stack((quotient + odd, quotient)) * period
        loads[far] = reordered
    return y, loads


def retire(p, eps, load):
    """Full charge for a committed substitution under the archived endpoint convention."""
    half = p["L"] / 2
    tau = half / p["E"] + p["A"] * load
    remaining = np.full_like(load, half)
    density = load / half**2
    penalty = np.zeros_like(load)
    for k in range(math.ceil(float(np.max(tau, initial=0.0)))):
        weight = np.clip(tau - k, 0., 1.)
        speed = 1 / (1 / p["E"] + np.maximum(p["A"] * density * (2 * remaining - 1), 0.))
        move = np.where((weight > 0) & (load > 0), np.minimum(speed, remaining), 0.)
        off = density * move * (2 * remaining - move)
        late = np.maximum((eps + k*p["derived"]["V"] - (half - remaining)) / p["derived"]["V"], 0.)
        penalty += p["mu"] * weight * late * off
        remaining -= move
    return tau, p["c_M"] * tau, penalty


def simulate(config, noise, policy, *, trace=False):
    """Evaluate one nonanticipative vector policy with supplied common innovations.

    policy(state) returns a one-dimensional integer array with one decision per
    path: -1 idle, 0 or 1 replace that in-service rank. No future noise or end
    state is exposed. Returned actions are shaped (epoch,path).
    """
    p = config
    samples = np.asarray(noise, dtype=float)
    if samples.ndim != 3 or samples.shape[0] != p["steps"] or samples.shape[2] != 2 or not np.isfinite(samples).all():
        raise ValueError("Expected finite innovations with shape (steps,paths,2)")
    n = samples.shape[1]
    if n < 1:
        raise ValueError("Empty sample")
    delta, L, V = p["Delta"], p["L"], p["derived"]["V"]
    schedule0 = np.asarray(p["derived"]["schedule"]["initial"])
    start = p["initial_state"]
    y = np.tile(schedule0 - start["epsilon"], (n,1))
    loads = np.tile(np.array(start["O"], dtype=float), (n,1))
    residual = np.full(n, start["tau_R"][0], dtype=float)
    park = np.full(n, start["y_R"][0], dtype=float)
    totals = np.zeros((n, len(COST_NAMES)))
    epochs = p["steps"] // delta
    actions = np.empty((epochs,n), dtype=np.int8)
    audit = []
    for epoch in range(epochs):
        tick = epoch * delta
        schedule = schedule0 + V*tick
        desired = schedule0 + V*(tick+delta)
        arc = (park[:,None] - desired[None,:]) % L
        distance = np.minimum(arc, L-arc)
        can = (residual[:,None] == 0) & (distance <= p["E"]*delta)
        state = {
            "tick": tick, "interval": delta, "schedule_speed": V,
            "position": y.copy(), "occupancy": loads.copy(), "epsilon": schedule-y,
            "headways": (y[:,::-1]-y) % L, "standby_residual": residual.copy(),
            "standby_position": park.copy(), "reachable": can.copy(),
            "scheduled_next": desired.copy(), "deadhead_distance": distance.copy(),
        }
        choice = np.asarray(policy(state))
        if choice.shape != (n,) or not np.issubdtype(choice.dtype, np.integer) or np.any((choice < -1) | (choice > 1)):
            raise ValueError("Policy must give one integer -1, 0 or 1 per path")
        rows = np.flatnonzero(choice >= 0)
        cols = choice[rows]
        if not np.all(can[rows,cols]):
            raise ValueError(f"Unready or unreachable dispatch at tick {tick}")
        actions[epoch] = choice
        if trace:
            before = totals[0].copy()
            log = {"tick": tick, "state": {k:state[k][0].tolist() for k in
                   ("epsilon","position","occupancy","headways","reachable","deadhead_distance")},
                   "standby_residual": float(residual[0]), "standby_position": float(park[0]),
                   "decision": int(choice[0]), "scheduled_next": desired.tolist()}
        for k in range(delta):
            gap = (y[:,::-1] - y) % L
            speed = p["E"] * (1 - p["lambda"] * p["B"] * gap)
            ratio = speed / (L/2)
            alight = ratio * (2-ratio)
            late = np.maximum((schedule0 + (tick+k)*V - y) / V, 0.)
            totals[:,0] += 0.5 * p["mu"] * p["lambda"] * np.sum(gap**2 / speed, axis=1)
            totals[:,1] += p["mu"] * np.sum(late * loads * alight, axis=1)
            loads = np.maximum(loads * (1-alight), 0.) + p["lambda"]*gap
            y,loads = ordered(y + speed + samples[tick+k], loads, L)
        residual = np.maximum(residual-delta, 0.)
        park = np.zeros_like(park)
        if len(rows):
            outgoing = y[rows,cols].copy()
            duration, vehicle, passenger = retire(p, desired[cols]-outgoing, loads[rows,cols])
            residual[rows] = duration
            park[rows] = outgoing
            totals[rows,2] += p["c_M"] * distance[rows,cols] / p["E"]
            totals[rows,3] += vehicle
            totals[rows,4] += passenger
            y[rows,cols] = desired[cols]
            loads[rows,cols] = 0.
            y,loads = ordered(y, loads, L)
        if trace:
            log["end_position"] = y[0].tolist()
            log["end_occupancy"] = loads[0].tolist()
            log["end_residual"] = float(residual[0])
            log["end_standby_position"] = float(park[0])
            log["stage_costs"] = (totals[0]-before).tolist()
            audit.append(log)
    if not np.all(np.isfinite(totals)) or np.min(totals) < 0:
        raise ValueError("Invalid simulation costs")
    return {"costs": totals, "actions": actions, "dispatches": np.sum(actions >= 0, axis=0),
            "decision_checks": n*epochs, "trace": audit}
