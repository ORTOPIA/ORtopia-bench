"""Exact schedule search for the equal-weight empirical delay and overtime risks."""

from collections import Counter
import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path


class EmpiricalTail:
    """CVaR of nonnegative excesses, with a fractional last scenario if needed."""

    def __init__(self, scenario_count, beta):
        self.mass = scenario_count * beta
        self.whole, self.remainder = divmod(self.mass.numerator, self.mass.denominator)

    def excess(self, descending_values, threshold):
        total = sum(max(0, value - threshold)
                    for value in descending_values[:self.whole]) * self.mass.denominator
        if self.remainder:
            total += self.remainder * max(0, descending_values[self.whole] - threshold)
        return Fraction(total, self.mass.numerator)


def meets_delay_limit(margin, adjustment, shape, position):
    """Compare against adjustment * position**shape without rounding."""
    if margin < adjustment or adjustment == 0 or shape == 0 or position == 1:
        return margin >= adjustment
    return (margin / adjustment) ** shape.denominator >= position ** shape.numerator


def verify_schedule(instance, order, slots):
    """Reconstruct thresholds and comparison records from the exported decisions."""
    visits = instance['visits']
    horizon = instance['horizon_seconds']
    required = dict(enumerate(instance['roster_counts']))
    if (len(order) != visits or Counter(order) != required or len(slots) != visits
            or any(type(slot) is not int or not 0 <= slot <= horizon for slot in slots)
            or any(earlier > later for earlier, later in zip(slots, slots[1:]))):
        raise ValueError('Invalid order or appointment times')

    beta = Fraction(*instance['beta'])
    exponent = Fraction(instance['p'])
    shape = (exponent - 1) / exponent
    adjustment = Fraction(instance['wasserstein_seconds']) / beta
    scenarios = instance['scenarios']
    prefixes = []
    for scenario in scenarios:
        prefix = [0]
        for position, kind in enumerate(order):
            prefix.append(prefix[-1] + scenario['durations_seconds'][position][kind])
        prefixes.append(prefix)

    mass = len(scenarios) * beta
    threshold_index = (mass.numerator - 1) // mass.denominator

    def risk(position, baseline):
        bounds = [max(baseline, max(slots[start] + prefix[position] - prefix[start]
                                    for start in range(position)))
                  for prefix in prefixes]
        threshold = sorted(bounds, reverse=True)[threshold_index]
        comparisons = [max(bound, threshold) for bound in bounds]
        return (1 - 1 / beta) * threshold - baseline + sum(comparisons) / mass

    for position in range(1, visits):
        tolerance = instance['planning_tolerances_seconds'][order[position]]
        if not meets_delay_limit(tolerance - risk(position, slots[position]),
                                 adjustment, shape, position):
            raise ValueError(f'Delay constraint failed at position {position}')
    return risk(visits, horizon)


def solve(instance, deadline, save):
    """Search orders, using the componentwise least feasible slots for each prefix.

    A scenario's completion satisfies completion = max(slot, prior completion)
    + selected service. Unrolling gives exactly the specified starting-position
    bounds, including for negative service values. Minimizing the comparison
    expression over its threshold gives the empirical upper-tail mean, with
    zero clipping at the slot (delay) or horizon (overtime).

    Delaying any earlier slot can only increase later scenario completions.
    Thus any feasible alternative to a chosen prefix has slots at least as
    large as the greedy prefix, by induction. A prefix that fails at the
    horizon has no feasible extension; a full greedy schedule minimizes
    overtime for its order because the upper-tail mean is monotone.
    """
    visits = instance['visits']
    counts = list(instance['roster_counts'])
    horizon = instance['horizon_seconds']
    beta = Fraction(*instance['beta'])
    tolerances = instance['planning_tolerances_seconds']
    base_adjustment = Fraction(instance['wasserstein_seconds']) / beta
    exponent = Fraction(instance['p'])
    shape = (exponent - 1) / exponent
    scenarios = instance['scenarios']
    tail = EmpiricalTail(len(scenarios), beta)
    service = [
        [tuple(scenario['durations_seconds'][position][kind] for scenario in scenarios)
         for kind in range(len(counts))]
        for position in range(visits)
    ]
    order, slots = [], []
    best = None

    def search(completions):
        nonlocal best
        if time.monotonic() >= deadline:
            return
        position = len(order)
        if position == visits:
            objective = tail.excess(sorted(completions, reverse=True), horizon)
            if best is None or objective < best:
                save(order, slots, objective)
                best = objective
            return
        ranked = sorted(completions, reverse=True)

        def delay_ok(kind, slot):
            margin = tolerances[kind] - tail.excess(ranked, slot)
            return meets_delay_limit(margin, base_adjustment, shape, position)

        for kind, count in enumerate(counts):
            if best == 0 or time.monotonic() >= deadline:
                return
            if count == 0:
                continue
            differences = service[position][kind]
            if position == 0:
                slot = 0
                next_completions = differences
            else:
                if not delay_ok(kind, horizon):
                    continue
                lower, upper = slots[-1], horizon
                while lower < upper:
                    middle = (lower + upper) // 2
                    if delay_ok(kind, middle):
                        upper = middle
                    else:
                        lower = middle + 1
                slot = lower
                next_completions = tuple(max(slot, completion) + duration
                                         for completion, duration in zip(completions, differences))
            counts[kind] -= 1
            order.append(kind)
            slots.append(slot)
            search(next_completions)
            slots.pop()
            order.pop()
            counts[kind] += 1

    search(())
    if best is None:
        raise RuntimeError('No feasible incumbent found')
    return best


def main():
    started = time.monotonic()
    remaining = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3600'))
    reserve = min(10, max(0.25, remaining / 10))
    instance_path, output_path = map(Path, sys.argv[1:3])
    raw = instance_path.read_bytes()
    instance = json.loads(raw, parse_float=Fraction)
    template_path = instance_path.with_name('solution_template.json')
    document = json.loads(template_path.read_bytes()) if template_path.is_file() else {}
    document.pop('template', None)
    document.setdefault('schema_version', 'benchmark.template.v1')
    document['problem_id'] = instance['problem_id']
    document['instance_sha256'] = hashlib.sha256(raw).hexdigest()
    temporary_path = output_path.with_name(output_path.name + f'.{os.getpid()}.tmp')

    def save(order, slots, objective):
        verified_objective = verify_schedule(instance, order, slots)
        if objective != verified_objective:
            raise ValueError('Objective differs from reconstructed overtime risk')
        document['decisions'] = {'order': order, 'slots': slots}
        document['objective'] = float(verified_objective)
        with temporary_path.open('w', encoding='utf-8') as stream:
            json.dump(document, stream, separators=(',', ':'), allow_nan=False)
            stream.write('\n')
        os.replace(temporary_path, output_path)

    solve(instance, started + max(0.1, remaining - reserve), save)


if __name__ == '__main__':
    main()
