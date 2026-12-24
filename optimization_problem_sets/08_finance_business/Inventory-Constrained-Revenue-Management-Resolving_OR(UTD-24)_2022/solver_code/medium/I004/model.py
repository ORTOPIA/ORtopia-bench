INSTANCE_SHA256 = "26b43ace6f69c7e22a6c8e0daac4e764c4a1f7dd20171b542d402964cbec2904"

import math
import numpy as np


def _decimal_ratio(value):
    """Represent an instance decimal exactly using two ordinary integers."""
    integer, _, decimals = str(value).partition(".")
    return int(integer + decimals), 10 ** len(decimals)


def _action_limits(data, scale):
    """Keep inverse-demand prices within the supplied decimal endpoints."""
    intercept_num, intercept_den = _decimal_ratio(data["intercept"])
    slope_num, slope_den = _decimal_ratio(data["slope"])

    def scaled_demand(price):
        price_num, price_den = _decimal_ratio(price)
        denominator = intercept_den * slope_den * price_den
        numerator = scale * (intercept_num * slope_den * price_den
                             - intercept_den * slope_num * price_num)
        return numerator, denominator

    low_price, high_price = data["continuous_price_interval"]
    lower_num, lower_den = scaled_demand(high_price)
    upper_num, upper_den = scaled_demand(low_price)
    return max(scale, -(-lower_num // lower_den)), upper_num // upper_den


def _scan_envelope(slopes, offsets, max_inventory, width, reverse):
    """Find the winning line in a prefix or suffix of the relevant index block.

    At query inventory j the legal lines are [j, j+width-1]. Blocks of
    length width split that window into a prefix and a suffix, each with
    sequential insertions and monotone slopes and queries.
    """
    if reverse:
        start = min(max_inventory + width - 1, (max_inventory // width + 1) * width - 1)
        line_indices = range(start, -1, -1)
        boundary = width - 1
    else:
        line_indices = range(max_inventory + width)
        boundary = 0
    winning_lines = [0] * (max_inventory + 1)
    winning_scores = [0.0] * (max_inventory + 1)
    hull = []
    head = 0
    for line in line_indices:
        if line % width == boundary:
            hull.clear()
            head = 0
        slope = slopes[line]
        offset = offsets[line]
        while len(hull) >= head + 2:
            previous, last = hull[-2], hull[-1]
            if ((offsets[previous] - offsets[last]) * (slope - slopes[last])
                    < (offsets[last] - offset) * (slopes[last] - slopes[previous])):
                break
            hull.pop()
        hull.append(line)
        if reverse:
            if line > max_inventory:
                continue
            inventory = line
            query = -inventory
        else:
            inventory = line - width + 1
            if inventory < 0:
                continue
            query = inventory
        while len(hull) >= head + 2:
            first, second = hull[head], hull[head + 1]
            if slopes[first] * query + offsets[first] > slopes[second] * query + offsets[second]:
                break
            head += 1
        best_line = hull[head]
        winning_lines[inventory] = best_line
        winning_scores[inventory] = slopes[best_line] * query + offsets[best_line]
    return np.asarray(winning_lines), np.asarray(winning_scores)


def _lattice_dp(data, scale, remaining):
    """Return the entire table for a completed lattice, or None on time limit."""
    periods = int(data["horizon"])
    max_inventory = round(data["inventory"] * scale)
    lower, upper = _action_limits(data, scale)
    width = upper - lower + 1
    intercept, slope = data["intercept"], data["slope"]
    tail = data["shock_tail"]
    middle = 1.0 - 2.0 * tail
    inventory = np.arange(max_inventory + 1)
    nominal_left = np.arange(-upper, max_inventory - lower + 1)
    successors_low = np.maximum(0, nominal_left + scale)
    successors_mid = np.maximum(0, nominal_left)
    successors_high = np.maximum(0, nominal_left - scale)

    expected_left = (tail * (successors_low + successors_high) + middle * successors_mid) / scale
    shifted_intercept = intercept + nominal_left / scale
    slopes = ((shifted_intercept + expected_left) / (slope * scale)).tolist()
    reverse_slopes = [-value for value in slopes]
    constant_offsets = -shifted_intercept * expected_left / slope
    shared_cost = (inventory / scale) ** 2 / slope

    previous_values = np.zeros(max_inventory + 1)
    actions = np.empty((periods, max_inventory + 1), dtype=np.dtype("<u2"))
    for period in range(periods - 1, -1, -1):
        if remaining() <= 0.25:
            return None
        offsets = (tail * (previous_values[successors_low] + previous_values[successors_high])
                   + middle * previous_values[successors_mid] + constant_offsets).tolist()
        prefix_line, prefix_score = _scan_envelope(slopes, offsets, max_inventory, width, False)
        suffix_line, suffix_score = _scan_envelope(reverse_slopes, offsets, max_inventory, width, True)
        chosen_line = np.where(prefix_score > suffix_score, prefix_line, suffix_line)
        actions[period] = inventory + upper - chosen_line
        previous_values = np.maximum(prefix_score, suffix_score) - shared_cost
    return actions


def _forward_value(data, scale, actions):
    """Propagate exact lattice transitions under the submitted policy, without interpolation."""
    mass = np.zeros(actions.shape[1])
    initial = round(data["inventory"] * scale)
    mass[initial] = 1.0
    tail = data["shock_tail"]
    outcomes = ((-scale, tail), (0, 1.0 - 2.0 * tail), (scale, tail))
    revenues = []
    for row in actions:
        states = np.flatnonzero(mass)
        weights = mass[states]
        demands = row[states].astype(np.int64)
        prices = (data["intercept"] - demands / scale) / data["slope"]
        next_mass = np.zeros_like(mass)
        for shock, probability in outcomes:
            sold = np.minimum(states, demands + shock)
            after_sale = states - sold
            branch_mass = probability * weights
            revenues.append(float(np.dot(branch_mass, prices * (sold / scale))))
            next_mass += np.bincount(after_sale, weights=branch_mass, minlength=mass.size)
        mass = next_mass
    return math.fsum(revenues)


def _pack_policy(data, scale, actions, value):
    """Store every row losslessly as comma-separated length:demand runs."""
    rows = []
    for row in actions:
        starts = np.concatenate(([0], np.flatnonzero(row[1:] != row[:-1]) + 1))
        lengths = np.diff(starts, append=row.size)
        rows.append(",".join(f"{length}:{demand}" for length, demand in zip(lengths, row[starts])))
    initial = round(data["inventory"] * scale)
    initial_demand = int(actions[0, initial]) / scale
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0515",
        "instance_sha256": INSTANCE_SHA256,
        "decisions": {
            "instance_id": data["case"],
            "objective_value": value,
            "reference_evaluation": {"expected_revenue": value, "method": "forward_probability_propagation"},
            "variables": {
                "policy_type": "inventory_lattice_demand_table",
                "ticks_per_unit": scale,
                "table_shape": list(actions.shape),
                "table_encoding": "One string per row: comma-separated length:demand_ticks runs",
                "demand_ticks_rows": rows,
                "lookup_rule": (
                    "Expand each run by repeating its demand_ticks exactly length times. "
                    "Rows are forward selling periods, starting at row 0. Columns are inventory ticks. "
                    "Use j = floor(ticks_per_unit * on_hand + 0.5), clipped to the table range. "
                    "With k the entry, quote (intercept - k/ticks_per_unit)/slope. "
                    "On the reachable lattice, update j to max(0, j - k - ticks_per_unit * shock)."
                ),
                "initial_price": (data["intercept"] - initial_demand) / data["slope"],
            },
        },
    }


def _unpack_policy(answer):
    policy = answer["decisions"]["variables"]
    actions = np.empty(policy["table_shape"], dtype=np.dtype("<u2"))
    for index, text in enumerate(policy["demand_ticks_rows"]):
        pairs = np.fromstring(text.replace(":", ","), sep=",", dtype=np.int64).reshape(-1, 2)
        actions[index] = np.repeat(pairs[:, 1], pairs[:, 0])
    return policy["ticks_per_unit"], actions


def solution_value(data, answer):
    """Evaluate the policy decoded from the decisions rather than trusting its reported value."""
    return _forward_value(data, *_unpack_policy(answer))


def solve_algorithm(data, remaining):
    """Refine completed lattices while keeping a replayable policy available."""
    best_scale = 1
    lower, upper = _action_limits(data, best_scale)
    nominal = round(data["inventory"] / data["horizon"])
    fallback = max(lower, min(upper, nominal))
    best_actions = np.full((data["horizon"], round(data["inventory"]) + 1), fallback, dtype="<u2")
    best_value = _forward_value(data, best_scale, best_actions)
    previous_seconds = 0.02
    previous_scale = 1
    for scale in (1, 4, 16, 64, 256, 512):
        started = remaining()
        if started < 1.5 * previous_seconds * scale / previous_scale + 0.5:
            break
        actions = _lattice_dp(data, scale, remaining)
        if actions is None:
            break
        value = _forward_value(data, scale, actions)
        if value > best_value:
            best_scale, best_actions, best_value = scale, actions, value
        previous_seconds = max(0.001, started - remaining())
        previous_scale = scale
    return _pack_policy(data, best_scale, best_actions, best_value)
