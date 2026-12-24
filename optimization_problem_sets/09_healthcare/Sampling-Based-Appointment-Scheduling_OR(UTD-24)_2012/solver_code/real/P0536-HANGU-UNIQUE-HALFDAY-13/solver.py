import heapq
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path
from statistics import median_low


def difference_model(rows, n, idle, wait):
    # Vertex 0 is A_1, vertices 1..n are the other appointments,
    # and each scenario has n start vertices for jobs 2 through n+1.
    count = len(rows)
    size = 1 + n + count * n
    price = [0] * size
    price[0] = -count * idle
    price[1:n + 1] = [-count * wait] * n
    prefix = [0] * size
    arcs = []
    for k, row in enumerate(rows):
        prev = 0
        elapsed = 0
        for i, duration in enumerate(row, 1):
            v = n + k * n + i
            arcs.append((prev, v, duration))
            arcs.append((i, v, 0))
            elapsed += duration
            prefix[v] = elapsed
            price[v] = wait + (idle if i == n else 0)
            prev = v
    return arcs, price, prefix


def solve_lp(arcs, price, deadline):
    import numpy as np
    from scipy.optimize import OptimizeWarning, linprog
    from scipy.sparse import coo_matrix

    triplets = np.asarray(arcs, dtype=np.int64)
    m = len(arcs)
    values = np.tile([1.0, -1.0], m)
    matrix = coo_matrix(
        (values, (np.repeat(np.arange(m), 2), triplets[:, :2].ravel())),
        shape=(m, len(price)),
    ).tocsc()
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        return None
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', OptimizeWarning)
        return linprog(
            np.asarray(price, dtype=float), A_ub=matrix,
            b_ub=-triplets[:, 2].astype(float),
            bounds=[(0, 0)] + [(None, None)] * (len(price) - 1),
            method='highs-ds', options={'time_limit': remaining, 'threads': 2},
        )


def solve_flow(arcs, price, prefix, deadline):
    # The dual sends flow from negative-price to positive-price vertices.
    # An arc for x[v] >= x[u] + d has flow cost -d.
    size = len(price)
    source, sink = size, size + 1
    graph = [[] for _ in range(size + 2)]

    def add(u, v, cap, cost):
        graph[u].append([v, len(graph[v]), cap, cost])
        graph[v].append([u, len(graph[u]) - 1, 0, -cost])

    left = sum(c for c in price if c > 0)
    for u, v, duration in arcs:
        add(u, v, left + 1, -duration)
    for v, c in enumerate(price):
        if c < 0:
            add(source, v, -c, 0)
        elif c > 0:
            add(v, sink, c, 0)

    # Negative prefix times give feasible initial reduced costs.
    h = [-p for p in prefix] + [0, -max(prefix)]
    size += 2
    inf = float('inf')
    push, pop = heapq.heappush, heapq.heappop
    while left:
        if time.monotonic() >= deadline:
            return None
        dist = [inf] * size
        parent = [None] * size
        dist[source] = 0
        queue = [(0, source)]
        while queue:
            d, u = pop(queue)
            if d != dist[u]:
                continue
            if u == sink:
                break
            base = d + h[u]
            for j, (v, rev, cap, cost) in enumerate(graph[u]):
                if cap:
                    candidate = base + cost - h[v]
                    if candidate < dist[v]:
                        dist[v] = candidate
                        parent[v] = (u, j)
                        push(queue, (candidate, v))
        limit = dist[sink]
        if limit == inf:
            return None
        for v, d in enumerate(dist):
            h[v] += min(d, limit)
        amount = left
        v = sink
        while v != source:
            u, j = parent[v]
            amount = min(amount, graph[u][j][2])
            v = u
        v = sink
        while v != source:
            u, j = parent[v]
            edge = graph[u][j]
            edge[2] -= amount
            graph[v][edge[1]][2] += amount
            v = u
        left -= amount
    return [h[0] - x for x in h[:size - 2]]


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = started + seconds - min(5.0, max(0.25, seconds * 0.05))
    for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
                'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
        os.environ[key] = '2'

    instance_path, output_path = map(Path, sys.argv[1:3])
    data = json.loads(instance_path.read_bytes())
    n = int(data['jobs'])
    rows = [tuple(map(int, sample['seconds'])) for sample in data['samples']]
    if len(rows) != int(data['draws']) or not rows or any(len(row) != n for row in rows):
        raise ValueError('Expected the full matrix of empirical duration samples')
    rates = data['rates']
    u = Fraction(str(rates['physician_idle']))
    o = Fraction(str(rates['patient_wait']))
    scale = math.lcm(u.denominator, o.denominator)
    idle, wait = int(u * scale), int(o * scale)
    best = None

    def evaluate_and_save(a):
        nonlocal best
        a = [int(x) for x in a]
        total = 0
        for row in rows:
            start = a[0]
            for duration, appointment in zip(row, a[1:]):
                complete = start + duration
                delta = complete - appointment
                if delta >= 0:
                    total += wait * delta
                    start = complete
                else:
                    total -= idle * delta
                    start = appointment
        if best is None or total < best:
            best = total
            submission = {
                'schema_version': 'benchmark.template.v1',
                'problem_id': data['problem_id'],
                'instance_sha256': '7cef757274d19d5e811498e6515c5ffc0e9310e6f5d39a6b42840ce7dcdadd5b',
                'decisions': {'appointments_seconds': a},
                'objective': total / (scale * len(rows)),
            }
            tmp = output_path.with_name(output_path.name + '.tmp')
            tmp.write_text(json.dumps(submission, ensure_ascii=False) + '\n', encoding='utf-8')
            os.replace(tmp, output_path)
        return total

    initial = [0]
    for i in range(n):
        initial.append(initial[-1] + median_low([row[i] for row in rows]))
    evaluate_and_save(initial)
    if best == 0 or time.monotonic() >= deadline:
        return

    # Scenario idle time telescopes to S_dummy minus total processing time.
    # Waiting is S_i - A_i. The resulting coefficients on the start
    # variables are nonnegative, so earliest feasible starts attain the cost.
    # The constraints are integer difference constraints, giving an integral
    # basic optimum after fixing A_1.
    arcs, price, prefix = difference_model(rows, n, idle, wait)
    constant = idle * sum(map(sum, rows))
    try:
        result = solve_lp(arcs, price, deadline)
    except (ImportError, OSError, RuntimeError, ValueError):
        result = None
    if result is not None and result.x is not None:
        rounded = [0] + [round(float(x)) for x in result.x[1:n + 1]]
        total = evaluate_and_save(rounded)
        if result.success and abs(total - (result.fun - constant)) < 0.1:
            return
    if time.monotonic() < deadline:
        potential = solve_flow(arcs, price, prefix, deadline)
        if potential is not None:
            evaluate_and_save(potential[:n + 1])


if __name__ == '__main__':
    main()
