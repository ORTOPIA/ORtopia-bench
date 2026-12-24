"""Closed-form solver for the fixed-batch busy-time pay problem."""

from decimal import Decimal, localcontext
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time


def ratio(pair):
    return Decimal(pair[0]) / pair[1]


def moments(summary):
    """Compute the empirical mean and variance from raw moments."""
    count, total, square_total = summary
    return (Decimal(total) / count,
            Decimal(count * square_total - total * total) / (count * count))


def dsum(values):
    return sum(values, Decimal(0))


def solve(data):
    """Intersect the share bounds; wage at participation makes P*w constant.

    The remaining cost, outsourcing, decreases in P, so the upper endpoint
    is optimal. Back off very slightly to keep the JSON numbers feasible.
    """
    drivers = data['N']
    batch_size = data['q']
    batches = data['m']
    num_orders = data['orders']
    gamma_arrival = ratio(data['gamma_a'])
    gamma_service = ratio(data['gamma_s'])
    limit = data['target_seconds']
    capacity = 1 - ratio(data['epsilon'])
    outside_cost = data['third_party_fen']
    arrival = {key: moments(row) for key, row in data['arrival'].items()}
    service = {key: moments(row) for key, row in data['service'].items()}
    arrival_rows = [arrival[str(key)] for key, _ in data['position']]
    service_rows = [service[str(key)] for _, key in data['position']]
    distance = data['beta_m'] * Decimal(batch_size + 1).sqrt()
    travel = [distance / speed for speed in data['speed_mps']]
    service_means = []
    service_vars = []
    for start in range(0, num_orders, batch_size):
        rows = service_rows[start:start + batch_size]
        service_means.append(dsum(row[0] for row in rows))
        service_vars.append(dsum(row[1] for row in rows))
    work = [mean + trip for mean, trip in zip(service_means, travel)]
    utilization_rate = (dsum(work) /
                        (drivers * dsum(row[0] for row in arrival_rows)))
    cost_hours = (dsum(work) + gamma_service * dsum(
        dsum(service_vars[batch] for batch in chain).sqrt()
        for chain in data['J']
    )) / (3600 * num_orders)
    opportunity = sorted(data['opportunity_fen_hour'])[:drivers]
    participation = (dsum(opportunity) + ratio(data['gamma_k']) *
                     Decimal(drivers).sqrt() * data['sigma_fen_hour']) / drivers

    deadline_terms = []
    for batch in range(batches):
        first = batch * batch_size
        rows = arrival_rows[first + 1:first + batch_size]
        arrival_bound = (dsum(row[0] for row in rows) +
                         gamma_arrival * dsum(row[1] for row in rows).sqrt())
        busy_bound = work[batch] + gamma_service * service_vars[batch].sqrt()
        deadline_terms.append((arrival_bound, busy_bound))
        for lookback in range(1, batch // drivers + 1):
            earliest = batch - lookback * drivers
            span = arrival_rows[(earliest + 1) * batch_size:first + 1]
            arrival_bound = (-dsum(row[0] for row in span) +
                             gamma_arrival * dsum(row[1] for row in span).sqrt())
            chain = range(earliest, batch + 1, drivers)
            busy_bound = (dsum(work[idx] for idx in chain) + gamma_service *
                          dsum(service_vars[idx] for idx in chain).sqrt())
            deadline_terms.append((arrival_bound, busy_bound))

    lower = Decimal(0)
    upper = min(Decimal(1), capacity / utilization_rate) if utilization_rate else Decimal(1)
    for numerator, intercept in deadline_terms:
        slope = limit - intercept
        if slope > 0:
            lower = max(lower, numerator / slope)
        elif slope < 0:
            upper = min(upper, numerator / slope)
        elif numerator > 0:
            raise ValueError('An invariant deadline bound is infeasible')
    if upper <= 0 or lower > upper or (utilization_rate == 0 and participation > 0):
        raise ValueError('No feasible share and positive wage')

    margin = Decimal('2e-15')
    inward = min(margin * upper, (upper - lower) / 2)
    candidate = upper - inward if upper < 1 or utilization_rate >= capacity else upper
    share = float(candidate)
    if Decimal(str(share)) > upper:
        share = math.nextafter(share, 0.0)
    share_dec = Decimal(str(share))

    utilization = share_dec * utilization_rate
    min_wage = participation / utilization if participation > 0 else Decimal('1e-12')
    wage = float(min_wage * (1 + margin))
    wage_dec = Decimal(str(wage))
    objective = cost_hours * share_dec * wage_dec + (1 - share_dec) * outside_cost
    if not (0 < share_dec <= 1 and wage_dec > 0 and utilization <= capacity
            and wage_dec * utilization >= participation):
        raise ArithmeticError('Exported share and wage fail the operating constraints')
    if any(numerator > share_dec * (limit - intercept)
           for numerator, intercept in deadline_terms):
        raise ArithmeticError('Exported share fails a deadline constraint')
    return share, wage, float(objective)


def main():
    started = time.monotonic()
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    export_at = started + max(0, seconds_left - 1)
    instance_path, output_path = map(Path, sys.argv[1:])
    raw = instance_path.read_bytes()
    data = json.loads(raw, parse_float=Decimal)
    with localcontext() as context:
        context.prec = 50
        share, wage, objective = solve(data)
    output = {
        'problem_id': data['topic'],
        'instance_sha256': hashlib.sha256(raw).hexdigest(),
        'schema_version': 'benchmark.template.v1',
        'decisions': {'P': share, 'busy_fen_hour': wage},
        'objective': objective,
        'units': {'P': 'fraction', 'busy_fen_hour': 'fen/hour', 'objective': 'fen/order'},
    }
    output_path.write_text(json.dumps(output, indent=2, allow_nan=False) + '\n', encoding='utf-8')
    if time.monotonic() < export_at:
        print(f'Objective: {objective:.12f} fen/order', file=sys.stderr)


if __name__ == '__main__':
    main()
