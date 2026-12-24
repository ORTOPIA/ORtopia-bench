import math

import numpy as np


_INSTANCE_SHA256 = "5d64c7b14bfa70eb1a815b821b9c7013c6c215df859fba3b2d921c3b232a343a"
_TIME_TICK = 1 / 1024
_ROUNDING_GUARD = 2e-7
_POISSON_TAIL_LIMIT = 1e-15


class _OutOfTime(Exception):
    pass


class _Interval:
    """Markdown state z=P*s-R; z alone is clipped for the upper relaxation."""

    def __init__(self, capacity, cap, top, arrival, scale):
        self.capacity = capacity
        self.width = cap + 1
        self.top = top
        self.scale = scale
        self.arrival = arrival
        self.max_units = round(top * scale)
        self.columns = np.arange(self.width, dtype=np.int32)[None, :]

    def hamiltonian(self, values, with_policy=False):
        """Maximize the lattice generator, optimizing the capped tail analytically."""
        current = values[:-1]
        intensity_tick = self.arrival / self.max_units
        gap = self.top + values[1:, -1:] - current
        lower = np.minimum(self.width - 1 - self.columns, self.max_units)
        ideal = np.rint(gap * (self.scale / 2))
        tail_marks = np.minimum(self.max_units, np.maximum(lower, ideal))
        best = np.zeros_like(values)
        best[:-1] = tail_marks * intensity_tick * (gap - tail_marks / self.scale)
        markdown = None
        if with_policy:
            markdown = np.where(best[:-1] > 0, tail_marks, 0).astype(np.uint16)
        np.maximum(best, 0, out=best)
        if self.width == 1:
            continuous_markdown = np.clip(gap * 0.5, 0, self.top)
            best[:-1] = (self.arrival / self.top) * continuous_markdown * (gap - continuous_markdown)
            return best, markdown
        scratch = np.empty_like(current)
        for offset in range(1, min(self.max_units + 1, self.width - 1)):
            usable = self.width - 1 - offset
            sliced = scratch[:, :usable]
            np.subtract(values[1:, offset:offset + usable], current[:, :usable], out=sliced)
            sliced += self.top - offset / self.scale
            sliced *= offset * intensity_tick
            incumbent = best[:-1, :usable]
            if with_policy:
                np.copyto(markdown[:, :usable], offset, where=sliced > incumbent)
            np.maximum(incumbent, sliced, out=incumbent)
        return best, markdown

    def evaluate(self, base, markdown, duration):
        """Uniformize the fixed-feedback CTMC on a time slab, summing its Poisson series."""
        controls = markdown[:, np.minimum(self.columns[0], markdown.shape[1] - 1)].astype(np.int32)
        targets = np.minimum(self.columns + controls, self.width - 1)
        prices = self.top - controls / self.scale
        highest = int(controls.max(initial=0))
        poisson_mean = duration * self.arrival * highest / self.max_units
        if poisson_mean == 0:
            return base.copy(), 0.0
        probs = controls / highest
        term = base.copy()
        result = base.copy()
        poisson = math.exp(-poisson_mean)
        index = 0
        while True:
            next_poisson = poisson * poisson_mean / (index + 1)
            ratio_bound = poisson_mean / (index + 2)
            if ratio_bound < 1 and next_poisson / (1 - ratio_bound) <= _POISSON_TAIL_LIMIT:
                return result, next_poisson / (1 - ratio_bound)
            index += 1
            poisson = next_poisson
            next_value = np.take_along_axis(term[1:], targets, axis=1)
            term[:-1] += probs * (prices + next_value - term[:-1])
            result[:-1] += poisson * (term[:-1] - base[:-1])

    def spatial_rate(self, *layers):
        """Use common-uniform rounding of z and z+P-a to bound rate/gain covariance."""
        slope = 1.0
        for layer in layers:
            diff = np.diff(layer, axis=1)
            slope = max(slope, abs(-1 + self.scale * float(diff.min())),
                        abs(-1 + self.scale * float(diff.max())))
        return self.arrival / self.top * slope / (4 * self.scale**2)


def _instance(data):
    horizon = float(data["T"])
    times = sorted({0.0, horizon, *data["sales_target_times"], *data["revenue_target_times"]})
    ticks = [round(time / _TIME_TICK) for time in times]
    assert all(tick * _TIME_TICK == time for tick, time in zip(ticks, times))
    count = math.floor(data["C"])
    top = float(data["p_bar"])
    arrival = float(data["Lambda"])
    xi, zeta = data["xi"], data["zeta"]
    sell_pen, cash_pen = data["beta_1"], data["beta_2"]
    return count, top, arrival, ticks, xi, zeta, sell_pen, cash_pen


def _solve_grid(data, scale, cap_amount, tolerance, deadline, schedule=None, need_policy=True):
    count, top, arrival, milestones, xi, zeta, sell_pen, cash_pen = _instance(data)
    sales = np.arange(count + 1, dtype=float)[:, None]
    upper_value = np.zeros((count + 1, 1))
    upper_error = 0.0
    spatial_error = 0.0
    temporal_error = 0.0
    milestone_error = 0.0
    intervals = []
    phases = {(-target * scale) % 1 for target in zeta if target > 0}
    phase = next(iter(phases)) if len(phases) == 1 else 0.0
    shifted_origin = (phase - 1) / scale if phase else 0.0
    for milestone in reversed(range(1, len(milestones))):
        active_cash = max(zeta[milestone:]) > 0
        origin = shifted_origin if active_cash else 0.0
        cap = round(cap_amount * scale) + int(origin < 0) if active_cash else 0
        engine = _Interval(count, cap, top, arrival, scale)
        markdown = origin + engine.columns / scale
        penalty = (sell_pen[milestone - 1] * np.maximum(xi[milestone] - sales, 0)
                   + cash_pen[milestone - 1] * np.maximum(zeta[milestone] - top * sales + markdown, 0)
                   * (zeta[milestone] > 0))
        cols = np.minimum(engine.columns[0], upper_value.shape[1] - 1)
        location = (-zeta[milestone] - origin) * scale if zeta[milestone] > 0 else 0
        fraction = location - math.floor(location)
        kink_error = cash_pen[milestone - 1] * fraction * (1 - fraction) / scale
        milestone_error += kink_error
        upper_error += kink_error
        upper_value = upper_value[:, cols] - penalty
        slope, _ = engine.hamiltonian(upper_value)
        left = milestones[milestone - 1]
        pos = milestones[milestone]
        step = min(256, pos - left)
        scheduled = iter(schedule[milestone - 1][::-1]) if schedule is not None else None
        group = []
        while pos > left:
            if deadline() <= 0:
                raise _OutOfTime
            if scheduled is not None:
                step = pos - next(scheduled)
            else:
                step = min(step, pos - left)
            duration = step * _TIME_TICK
            half_value = upper_value + (0.5 * duration) * slope
            half_slope, control = engine.hamiltonian(half_value, with_policy=need_policy)
            end_predict = upper_value + duration * (2 * half_slope - slope)
            end_slope, _ = engine.hamiltonian(end_predict)
            next_value = upper_value + (duration / 6) * (slope + 4 * half_slope + end_slope)
            next_slope, _ = engine.hamiltonian(next_value)
            first_control = upper_value + (duration / 3) * slope
            second_control = next_value - (duration / 3) * next_slope
            first_hamiltonian, _ = engine.hamiltonian(first_control)
            second_hamiltonian, _ = engine.hamiltonian(second_control)
            midpoint_derivative = (3 / duration) * (next_value - upper_value) - slope - next_slope
            rate_left = max(0., float(np.max(first_hamiltonian - (slope + 2 * midpoint_derivative) / 3)))
            rate_right = max(0., float(np.max(second_hamiltonian - (next_slope + 2 * midpoint_derivative) / 3)))
            temporal_rate = (rate_left + rate_right) / 4
            if scheduled is None and temporal_rate > tolerance and step > 4:
                step //= 2
                continue
            spatial_rate = 0 if cap == 0 else engine.spatial_rate(
                upper_value, first_control, second_control, next_value)
            temporal_error += duration * temporal_rate
            spatial_error += duration * spatial_rate
            upper_error += duration * (temporal_rate + spatial_rate + _ROUNDING_GUARD)
            upper_value, slope = next_value, next_slope
            pos -= step
            if control is not None and origin < 0:
                control = control[:, 1:].copy()
            group.append((pos, control))
            if scheduled is None and temporal_rate < tolerance * 0.1:
                step = min(2 * step, 8192)
        intervals.append(group[::-1])
    initial_weight = -shifted_origin * scale
    initial_potential = (1 - initial_weight) * float(upper_value[0, 0])
    if initial_weight:
        initial_potential += initial_weight * float(upper_value[0, 1])
    upper = min(count * top, initial_potential + upper_error)
    return upper, intervals[::-1], {
        "space_rate_integral": spatial_error,
        "time_residual_integral": temporal_error,
        "milestone_interpolation_allowance": milestone_error,
        "upper_numerical_allowance": _ROUNDING_GUARD * data["T"],
        "uncorrected_supersolution_initial_value": initial_potential,
        "internal_markdown_origin": shifted_origin,
        "actual_upper_markdown_cap": cap_amount + phase / scale,
    }


def _evaluate_policy(data, scale, groups, deadline):
    count, top, arrival, milestones, xi, zeta, sell_pen, cash_pen = _instance(data)
    payoff_range = top * count + sum(beta * target for beta, target in zip(sell_pen, xi[1:])) + sum(
        beta * target for beta, target in zip(cash_pen, zeta[1:]))
    previous = np.zeros((count + 1, 1))
    lower_error = 0.0
    sales = np.arange(count + 1, dtype=float)[:, None]
    for milestone in reversed(range(1, len(milestones))):
        cap = round(top * count * scale) if max(zeta[milestone:]) > 0 else 0
        engine = _Interval(count, cap, top, arrival, scale)
        revenue = np.maximum(top * sales - engine.columns / scale, 0)
        previous = previous[:, np.minimum(engine.columns[0], previous.shape[1] - 1)]
        previous -= sell_pen[milestone - 1] * np.maximum(xi[milestone] - sales, 0)
        previous -= cash_pen[milestone - 1] * np.maximum(zeta[milestone] - revenue, 0)
        end = milestones[milestone]
        assert groups[milestone - 1][0][0] == milestones[milestone - 1]
        for start, control in reversed(groups[milestone - 1]):
            if deadline() <= 0:
                raise _OutOfTime
            assert end > start
            assert np.max(control) <= engine.max_units
            previous, tail = engine.evaluate(previous, control, (end - start) * _TIME_TICK)
            lower_error += payoff_range * tail + _ROUNDING_GUARD
            end = start
    return float(previous[0, 0]), lower_error


_DIGITS = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"


def _write_integer(stream, value):
    while value >= 32:
        stream.append(_DIGITS[32 | (value & 31)])
        value >>= 5
    stream.append(_DIGITS[value])


def _read_integers(stream):
    digits = {char: value for value, char in enumerate(_DIGITS.decode("ascii"))}
    value, shift = 0, 0
    for char in stream:
        digit = digits[char]
        value |= (digit & 31) << shift
        if digit >= 32:
            shift += 5
        else:
            yield value
            value, shift = 0, 0
    if shift:
        raise ValueError("Incomplete variable-length integer")


def _pack(block):
    """Encode nonzero mixed differences along time and markdown."""
    differences = np.array(block, dtype=np.int32, copy=True)
    differences[1:] = differences[1:] - differences[:-1]
    differences[..., 1:] = differences[..., 1:] - differences[..., :-1]
    flat = differences.ravel()
    indices = np.flatnonzero(flat)
    stream = bytearray()
    previous = -1
    for index, delta in zip(indices.tolist(), flat[indices].tolist()):
        _write_integer(stream, index - previous - 1)
        _write_integer(stream, 2 * delta if delta >= 0 else -2 * delta - 1)
        previous = index
    return stream.decode("ascii")


def _unpack(block):
    shape = block["shape"]
    differences = np.zeros(math.prod(shape), dtype=np.int32)
    decoded = _read_integers(block["markdown_ticks"])
    position = -1
    for zeros in decoded:
        position += zeros + 1
        delta = next(decoded)
        differences[position] = -(delta // 2) - 1 if delta % 2 else delta // 2
    grid = differences.reshape(shape)
    np.cumsum(grid, axis=-1, dtype=np.int32, out=grid)
    np.cumsum(grid, axis=0, dtype=np.int32, out=grid)
    return grid


def _answer(data, scale, cap_amount, result, evaluation):
    upper, slabs, details = result
    nominal, lower_error = evaluation
    lower = nominal - lower_error
    details = dict(details, lower_numerical_and_poisson_allowance=lower_error)
    groups = []
    for group in slabs:
        ticks = [pos for pos, _ in group]
        block = np.stack([control for _, control in group])
        groups.append({"start_ticks": ticks, "shape": list(block.shape), "markdown_ticks": _pack(block)})
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0486",
        "instance_sha256": _INSTANCE_SHA256,
        "decisions": {
            "instance_id": data["metadata"]["instance_id"],
            "status": "feasible",
            "objective": nominal,
            "absolute_gap_upper": upper - lower,
            "policy": {
                "type": "piecewise_constant_feedback",
                "encoding": "sparse_mixed_differences_varint_v1",
                "alphabet": _DIGITS.decode("ascii"),
                "time_tick": _TIME_TICK,
                "price_tick": 1 / scale,
                "capacity": math.floor(data["C"]),
                "max_price": data["p_bar"],
                "horizon": data["T"],
                "blocks": groups,
            },
            "certificate": {
                "type": "continuous_time_bellman_residual_and_uniformization",
                "L": lower, "U": upper,
                "policy_value_estimate": nominal,
                "upper_markdown_cap": cap_amount,
                "details": details,
            },
        },
        "objective_value": nominal,
    }


def decode_policy(answer):
    """Return the executable rule (time, sales, actual markdown ticks) -> price."""
    policy = answer["decisions"]["policy"]
    starts = []
    tables = []
    for block in policy["blocks"]:
        starts.extend(block["start_ticks"])
        tables.extend(_unpack(block))
    starts = np.asarray(starts, dtype=np.int32)
    tick, price_tick = policy["time_tick"], policy["price_tick"]
    top = policy["max_price"]
    cap = policy["capacity"]

    def quote(time, sold, markdown_ticks):
        if sold >= cap or time >= policy["horizon"]:
            return top
        table = tables[max(0, starts.searchsorted(time / tick, side="right") - 1)]
        return top - price_tick * int(table[sold, min(markdown_ticks, table.shape[1] - 1)])

    return quote


def solve_algorithm(data, remaining):
    best = None
    for scale, cap_amount, tolerance in ((8, 8, .015), (16, 8, .004), (32, 8, .001),
                                         (64, 8, .00036), (128, 8, .00014)):
        if best is not None and remaining() < 8:
            break
        deadline = (lambda: remaining() - 4) if best is not None else remaining
        try:
            result = _solve_grid(data, scale, cap_amount, tolerance, deadline)
            evaluation = _evaluate_policy(data, scale, result[1], deadline)
        except _OutOfTime:
            break
        nominal, lower_error = evaluation
        if best is None or nominal >= best["decisions"]["objective"]:
            best = _answer(data, scale, cap_amount, result, evaluation)
    if best is None:
        raise RuntimeError("Time expired before the initial pricing certificate was complete")
    return best


def solution_value(data, answer):
    return float(answer["decisions"]["objective"])
