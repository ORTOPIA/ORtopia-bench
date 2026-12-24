from bisect import bisect_right
import math

import numpy as np


class _OutOfTime(Exception):
    pass


def _quadratic_price(price_cap, delta, low, high):
    return np.clip((price_cap - delta) * 0.5, low, high)


class _Bellman:
    """Finite revenue layers, or just inventory after the active milestone.

    The upper model stores an optimistic cumulative revenue. Its action
    interval [(j-1)*tick,j*tick] credits j ticks for the terminal milestone,
    but earns only its actual price as current revenue. At or above the goal
    all accounting states coalesce. The lower model uses lattice prices until
    a sale would clear the revenue target, where any clearing price is valid.
    """

    def __init__(self, stock, price_cap, arrival_rate, goal, ticks_per_unit):
        self.stock = stock
        self.price_cap = price_cap
        self.tick = 1.0 / ticks_per_unit
        self.ratio = arrival_rate / price_cap
        self.arrival_rate = arrival_rate
        self.goal = goal
        self.cap = math.ceil(goal * ticks_per_unit)
        self.ticks_per_unit = ticks_per_unit
        self.price_ticks = round(price_cap * ticks_per_unit)
        self.shape = (stock + 1, self.cap + 1)
        segments = [np.arange(min(self.cap, sold * self.price_ticks) + 1)
                    for sold in range(stock)]
        self.sold = np.repeat(np.arange(stock), [len(row) for row in segments])
        self.revenue = np.concatenate(segments)
        self.block = max(4, round(math.sqrt(self.price_ticks)))
        starts = np.arange(0, self.price_ticks + 1, self.block, dtype=np.int32)
        stops = np.minimum(starts + self.block - 1, self.price_ticks)
        self.sold_col = self.sold[:, None]
        self.rev_col = self.revenue[:, None]
        self.max_unsat = np.minimum(self.cap - 1 - self.rev_col, self.price_ticks)
        self.blocks = {}
        if self.cap:
            for upper in (False, True):
                left = np.broadcast_to(starts[None, :], (len(self.sold), len(starts)))
                if upper:
                    left = np.maximum(left, 1)
                right = np.minimum(stops[None, :], self.max_unsat)
                allowed = left <= right
                right = np.maximum(right, 0)
                self.blocks[upper] = (left, right, allowed, self.rev_col + right,
                                      np.maximum(left - int(upper), 0) * self.tick,
                                      right * self.tick)

    def hamiltonian(self, value, upper=False, need_policy=False):
        """Global maximization in every layer; interval screening is exact.

        A coarse interval bound substitutes a running maximum of the next-layer
        value for the unknown successor. Each surviving interval is exhausted
        over its ticks. Within one upper tick the Hamiltonian is a quadratic.
        """
        price_cap = self.price_cap
        tick = self.tick
        sold = self.sold
        revenue = self.revenue
        here = value[sold, revenue]
        sat_delta = value[sold + 1, self.cap] - here
        sat_min = (np.maximum((self.cap - revenue - 1) * tick, 0.0)
                   if upper else np.maximum(self.goal - revenue * tick, 0.0))
        selected = _quadratic_price(price_cap, sat_delta, sat_min, price_cap)
        selected = np.minimum(selected, price_cap)
        best = (price_cap - selected) * (selected + sat_delta)
        destinations = np.full(sold.size, self.cap, dtype=np.int32)
        if self.cap:
            zero_delta = value[sold + 1, revenue] - here
            use_zero = price_cap * zero_delta > best
            best = np.where(use_zero, price_cap * zero_delta, best)
            selected = np.where(use_zero, 0.0, selected)
            destinations = np.where(use_zero, revenue, destinations)
            left, right, allowed, targets, price_low, price_high = self.blocks[upper]
            deltas = value[self.sold_col + 1, targets] - here[:, None]
            if upper:
                prices = _quadratic_price(price_cap, deltas, price_high - tick, price_high)
            else:
                prices = price_high
            gains = np.where(allowed, (price_cap - prices) * (prices + deltas), -np.inf)
            rows = np.arange(sold.size)
            winners = np.argmax(gains, axis=1)
            better = gains[rows, winners] > best
            best = np.where(better, gains[rows, winners], best)
            selected = np.where(better, prices[rows, winners], selected)
            destinations = np.where(better, targets[rows, winners], destinations)

            prefix = np.maximum.accumulate(value, axis=1)
            deltas = prefix[self.sold_col + 1, targets] - here[:, None]
            prices = _quadratic_price(price_cap, deltas, price_low, price_high)
            optimistic = (price_cap - prices) * (prices + deltas)
            kept_rows, kept_blocks = np.nonzero(allowed & (optimistic >= best[:, None] - 2e-9))
            if kept_rows.size:
                fine = (left[kept_rows, kept_blocks, None]
                        + np.arange(self.block, dtype=np.int32))
                good = fine <= right[kept_rows, kept_blocks, None]
                fine = np.minimum(fine, right[kept_rows, kept_blocks, None])
                fine_targets = revenue[kept_rows, None] + fine
                fine_delta = value[sold[kept_rows, None] + 1, fine_targets] - here[kept_rows, None]
                high = fine * tick
                prices = (_quadratic_price(price_cap, fine_delta, high - tick, high)
                          if upper else high)
                gains = np.where(good, (price_cap - prices) * (prices + fine_delta), -np.inf)
                columns = np.argmax(gains, axis=1)
                seq = np.arange(kept_rows.size)
                local = gains[seq, columns]
                np.maximum.at(best, kept_rows, local)
                if need_policy:
                    keep = local == best[kept_rows]
                    ids = kept_rows[keep]
                    selected[ids] = prices[seq[keep], columns[keep]]
                    destinations[ids] = fine_targets[seq[keep], columns[keep]]
        gradient = np.zeros_like(value)
        gradient[sold, revenue] = self.ratio * best
        if not need_policy:
            return gradient
        prices = np.full(self.shape, self.price_cap)
        target = np.broadcast_to(np.arange(self.cap + 1), self.shape).copy()
        prices[sold, revenue] = selected
        target[sold, revenue] = destinations
        return gradient, prices, target


def _time_windows(duration, resolution):
    """Dyadic windows in time-to-go, refined toward the landmark."""
    end = 0.0
    while end < duration:
        desired = min((1.0 + end) / resolution, 2.0)
        step = math.ldexp(1.0, math.frexp(desired)[1] - 1)
        begin, end = end, min(end + step, duration)
        yield begin, end


def _propagate_policy(operator, value, prices, targets, step):
    """Evaluate one fixed feedback window by Markov uniformization.

    The uniformized transition has reward a on a sale and zero otherwise.
    Its k-fold application is conditional on k independent Poisson ticks.
    Any omitted terms are bounded by the span of all possible payoffs.
    """
    active = slice(0, operator.stock)
    rates = operator.ratio * (operator.price_cap - prices[active])
    nu = float(np.max(rates, initial=0.0))
    if not nu or not step:
        return value.copy(), 0.0
    probability = rates / nu
    successor = targets[active]
    sold = np.arange(1, operator.stock + 1)[:, None]
    inside = nu * step
    repeats = max(1, math.ceil(inside / 8.0))
    inside /= repeats
    error = 0.0
    result = value
    for _ in range(repeats):
        weight = math.exp(-inside)
        conditional = result.copy()
        average = result.copy()
        count = 0
        while True:
            count += 1
            weight *= inside / count
            conditional[active] += probability * (
                prices[active] + conditional[sold, successor] - conditional[active])
            average += weight * (conditional - result)
            if count + 1 > inside:
                tail = weight * inside / (count + 1) / (1.0 - inside / (count + 2))
                if tail <= 2e-16:
                    break
        span = float(np.max(result) - np.min(result)) + operator.stock * operator.price_cap
        error += tail * span + 2e-10
        result = average
    return result, error


def _upper_window(operator, value, step):
    """One polynomial comparison certificate, in backward time.

    B0, B1, B2 are quadratic Bernstein control points. The derivative control
    values, elevated to degree 2, are H(B0), H(B1), 2H(B1)-H(B0). Convexity of
    the Bellman operator componentwise implies H(W)-W' <= theta**2 * defect.
    Add step * theta**3 / 3 times correction. The successor is in the next
    inventory layer, so correction is obtained by backward substitution.
    """
    first = operator.hamiltonian(value, upper=True)
    control = value + 0.5 * step * first
    middle = operator.hamiltonian(control, upper=True)
    last = value + step * middle
    final = operator.hamiltonian(last, upper=True)
    left_slope = (control - value) * (2.0 / step)
    center_slope = (last - value) / step
    right_slope = (last - control) * (2.0 / step)
    if (max(np.max(np.abs(value)), np.max(np.abs(control)), np.max(np.abs(last))) >= 512
            or max(np.max(np.abs(left_slope)), np.max(np.abs(center_slope)),
                   np.max(np.abs(right_slope))) >= 32768):
        raise ArithmeticError("The arithmetic envelope for the certificate was exceeded.")
    local_roundoff = 2e-10
    uniform_defect = max(0.0, float(np.max(first - left_slope)),
                         float(np.max(middle - center_slope))) + local_roundoff
    correction = np.maximum(final - right_slope + local_roundoff, 0.0)
    factor = math.nextafter((step * operator.arrival_rate) / 3.0, math.inf)
    for sold in range(operator.stock - 1, -1, -1):
        after = correction[sold + 1]
        onward = np.maximum.accumulate(after[::-1])[::-1]
        correction[sold] = np.nextafter(
            correction[sold] + np.nextafter(factor * onward, np.inf), np.inf)
    endpoint = (last + step * uniform_defect
                + math.nextafter(step / 3.0, math.inf) * correction)
    return np.nextafter(endpoint + 2e-12, np.inf)


def _solve_phase(operator, terminal_lower, terminal_upper, start, finish,
                 resolution, remaining):
    lower = terminal_lower.copy()
    upper = terminal_upper.copy()
    total_error = 0.0
    windows = []
    for begin, end in _time_windows(finish - start, resolution):
        if remaining() < 1.5:
            raise _OutOfTime
        step = end - begin
        gradient = operator.hamiltonian(lower)
        _, price, next_rev = operator.hamiltonian(lower + step * 0.5 * gradient, need_policy=True)
        lower, error = _propagate_policy(operator, lower, price, next_rev, step)
        total_error += error
        upper = _upper_window(operator, upper, step)
        windows.append((finish - end, price, next_rev))
    windows.reverse()
    return lower, upper, total_error, windows


def _phase_table(operator, windows, end, first_states):
    """Emit only prices reachable along some finite sales history."""
    reachable = [set() for _ in range(operator.stock + 1)]
    for sold, state in first_states:
        reachable[sold].add(state)
    entries = []
    for start, prices, next_rev in windows:
        feedback = []
        for sold in range(operator.stock):
            states = sorted(reachable[sold])
            layer = []
            for state in states:
                price = float(prices[sold, state])
                layer.append([int(state), price])
                if price < operator.price_cap:
                    reachable[sold + 1].add(int(next_rev[sold, state]))
            feedback.append(layer)
        entries.append([start, feedback])
    return {"until": end, "revenue_cap": operator.goal,
            "revenue_tick": operator.tick, "cap_index": operator.cap,
            "windows": entries}, [(sold, state) for sold, states in enumerate(reachable)
                                 for state in sorted(states)]


def policy_price(policy, time, sold, revenue):
    """Replayable quote for a pre-transaction state at a given calendar time."""
    if sold >= policy["inventory_capacity"] or time >= policy["horizon"]:
        return policy["price_cap"]
    for phase in policy["phases"]:
        if time < phase["until"]:
            calendar = phase["windows"]
            window = bisect_right(calendar, time, key=lambda item: item[0]) - 1
            key = (phase["cap_index"] if revenue >= phase["revenue_cap"] else
                   round(revenue / phase["revenue_tick"]))
            entries = calendar[window][1][sold]
            index = bisect_right(entries, key, key=lambda item: item[0]) - 1
            if index >= 0 and entries[index][0] == key:
                return entries[index][1]
            return policy["price_cap"]
    return policy["price_cap"]


def _settings(data):
    dates = sorted({0.0, float(data["T"]), *data["sales_target_times"], *data["revenue_target_times"]})
    return (math.floor(data["C"]), float(data["p_bar"]), float(data["Lambda"]),
            dates, list(map(float, data["xi"])), list(map(float, data["zeta"])),
            list(map(float, data["beta_1"])), list(map(float, data["beta_2"])))


def _candidate(data, remaining, ticks, pre_res, post_res):
    stock, price_cap, arrival_rate, dates, xi, zeta, beta_sales, beta_rev = _settings(data)
    if len(dates) != 3 or xi[2] != 0 or zeta[2] != 0:
        raise ValueError("The two-phase certificate requires the assigned single-active-date instance.")
    post = _Bellman(stock, price_cap, arrival_rate, 0.0, ticks)
    zeros = np.zeros(post.shape)
    post_value, post_upper, post_error, post_windows = _solve_phase(
        post, zeros, zeros, dates[1], dates[2], post_res, remaining)
    pre = _Bellman(stock, price_cap, arrival_rate, zeta[1], ticks)
    grid_y = np.minimum(np.arange(pre.cap + 1) * pre.tick, zeta[1])
    penalty = (beta_sales[0] * np.maximum(xi[1] - np.arange(stock + 1)[:, None], 0.0)
               + beta_rev[0] * np.maximum(zeta[1] - grid_y[None, :], 0.0))
    lower, upper, pre_error, pre_windows = _solve_phase(
        pre, post_value - penalty, post_upper - penalty,
        dates[0], dates[1], pre_res, remaining)
    first, at_date = _phase_table(pre, pre_windows, dates[1], [(0, 0)])
    second, _ = _phase_table(post, post_windows, dates[2], [(sold, 0) for sold, _ in at_date])
    policy = {
        "type": "time_window_inventory_revenue_feedback_v1",
        "horizon": dates[-1], "inventory_capacity": stock, "price_cap": price_cap,
        "phases": [first, second],
    }
    evaluated = float(lower[0, 0])
    lower_error = post_error + pre_error + 1e-8
    lb = evaluated - lower_error
    ub = float(upper[0, 0])
    certificate = {
        "type": "rounded_revenue_bellman_bernstein_v1",
        "L": lb, "U": ub,
        "policy_value_numerical_error": lower_error,
        "upper_local_hamiltonian_and_slope_padding": 2e-10,
        "upper_endpoint_arithmetic_padding": 2e-12,
        "parameters": {"ticks_per_unit": ticks, "pre_resolution": pre_res,
                       "post_resolution": post_res},
        "upper_phase_start_values": [ub, post_upper[:, 0].tolist()],
    }
    return _answer(data, policy, certificate, evaluated)


def _answer(data, policy, certificate, evaluated):
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0486",
        "instance_sha256": "3fd2ede4aabcd9b59ec5f229fdca6acc9afc1b6c91942dc62d2c5f1578aeb830",
        "decisions": {
            "instance_id": data["metadata"]["instance_id"],
            "status": "feasible",
            "objective": evaluated,
            "absolute_gap_upper": certificate["U"] - certificate["L"],
            "policy": policy,
            "certificate": certificate,
        },
        "objective_value": evaluated,
    }


def solution_value(data, answer):
    return answer["decisions"]["objective"]


def _capped_poisson(mean, cap):
    if not cap:
        return [1.0]
    masses = [math.exp(-mean)]
    for count in range(1, cap):
        masses.append(masses[-1] * mean / count)
    masses.append(max(0.0, 1.0 - math.fsum(masses)))
    return masses


def _constant_price_fallback(data):
    stock, price_cap, arrival_rate, dates, xi, zeta, beta_sales, beta_rev = _settings(data)
    means = [sum((stock, math.sqrt(stock))), sum((stock, 2 * math.sqrt(stock)))]
    prices = [price_cap * (1.0 - min(1.0, mean / (arrival_rate * (stop - start))))
              for mean, start, stop in zip(means, dates[:-1], dates[1:])]
    rates = [arrival_rate * (1.0 - price / price_cap) for price in prices]
    upper = stock * price_cap
    expected = 0.0
    for sold, probability in enumerate(_capped_poisson(rates[0] * dates[1], stock)):
        first_revenue = prices[0] * sold
        penalty = (beta_sales[0] * max(0.0, xi[1] - sold)
                   + beta_rev[0] * max(0.0, zeta[1] - first_revenue))
        tail = _capped_poisson(rates[1] * (dates[2] - dates[1]), stock - sold)
        expected += probability * (first_revenue - penalty + prices[1] *
                                   math.fsum(count * mass for count, mass in enumerate(tail)))
    policy = {
        "type": "time_window_inventory_revenue_feedback_v1",
        "horizon": dates[-1], "inventory_capacity": stock, "price_cap": price_cap,
        "phases": [{"until": stop, "revenue_cap": 0.0, "revenue_tick": 1.0,
                    "cap_index": 0, "windows": [[start, [[[0, price]] for _ in range(stock)]]]}
                   for start, stop, price in zip(dates[:-1], dates[1:], prices)],
        "semantics": "Use the listed constant phase quote unless inventory is exhausted.",
    }
    certificate = {
        "type": "capped_poisson_and_inventory_bound_v1",
        "L": expected - 1e-8, "U": upper,
    }
    return _answer(data, policy, certificate, expected)


def solve_algorithm(data, remaining):
    best = _constant_price_fallback(data)
    refinements = ((2.5, 8, 32, 32), (12, 16, 64, 64),
                   (48, 32, 128, 128), (150, 64, 128, 128))
    for minimum_seconds, ticks, pre_resolution, post_resolution in refinements:
        if remaining() < minimum_seconds:
            break
        try:
            candidate = _candidate(data, remaining, ticks, pre_resolution, post_resolution)
        except _OutOfTime:
            break
        if candidate["objective_value"] > best["objective_value"]:
            best = candidate
    return best
