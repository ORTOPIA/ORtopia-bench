"""P0408. Replay an executable schedule, including parallel flights and waiting."""
from collections import Counter, defaultdict
import math
import numbers
import numpy as np

TOL = 1e-5


def _id(x):
    if isinstance(x, bool) or not isinstance(x, numbers.Integral):
        raise ValueError("Expected an integer index")
    return int(x)


def _real(x):
    if isinstance(x, bool) or not isinstance(x, numbers.Real) or not math.isfinite(x):
        raise ValueError("Expected a finite number")
    return float(x)


def _close(observed, expected, name):
    if abs(_real(observed) - expected) > TOL:
        raise ValueError("Inconsistent " + name)


def _replay(initial, capacity, tasks, speed, loading, distance, rows, counts=None):
    positions = [v for v, num in enumerate(initial) for _ in range(num)]
    free = [0.] * len(positions)
    deliveries, empty = set(), Counter()
    events = defaultdict(Counter)
    empty_km, total_km = [], []
    for row in sorted(rows, key=lambda r: _real(r['start_loading'])):
        k, i, j = (_id(row[key]) for key in ('drone', 'origin', 'destination'))
        if not 0 <= k < len(positions) or positions[k] != i or not 0 <= j < len(initial) or i == j:
            raise ValueError("Drone or site continuity")
        km = distance(i, j)
        tid = row['task_id']
        if tid is None:
            release = load = 0
            empty[i, j] += 1
            empty_km.append(km)
        else:
            tid = _id(tid)
            if tid not in tasks or tid in deliveries or tasks[tid][:2] != (i, j):
                raise ValueError("Wrong, unknown or repeated task")
            deliveries.add(tid)
            release = tasks[tid][2]
            load = loading
        start = _real(row['start_loading'])
        if start < 0 or start + TOL < max(release, free[k]):
            raise ValueError("Task release or drone availability")
        depart = start + load
        arrive = depart + 1000 * km / speed
        finish = arrive + load
        if not math.isfinite(finish) or (km > 0 and arrive <= depart):
            raise ValueError("Flight time outside numerical resolution")
        for key, value in (('departure', depart), ('arrival', arrive),
                           ('service_end', finish), ('distance_km', km)):
            if key in row:
                _close(row[key], value, key)
        events[depart][i] -= 1
        events[arrive][j] += 1
        free[k], positions[k] = finish, j
        total_km.append(km)

    if deliveries != tasks.keys() or (counts is not None and counts != empty):
        raise ValueError("Schedule does not realize the required flight multiset")
    # A feasible drone trace also proves every cut touching a delivery is
    # crossed from an initially occupied component, and fixes final balances.
    stock = list(initial)
    for time in sorted(events):
        for v, change in events[time].items():
            stock[v] += change
            if not 0 <= stock[v] <= capacity[v]:
                raise ValueError(f"Parking capacity at site {v}, time {time}")
    return dict(passed=True, objective=math.fsum(empty_km), total_distance_km=math.fsum(total_km),
                scheduled_legs=len(rows), served_tasks=len(deliveries))


def verify(d, a, s):
    """NPZ format. The published route length is in metres."""
    legs, times = s['legs'], s['times']
    try:
        if (legs.ndim != 2 or legs.shape[1] != 4 or legs.dtype.kind not in 'iu'
                or times.shape != (len(legs), 2) or times.dtype.kind not in 'iuf'):
            raise ValueError("Invalid leg or time array")
        xy, release = a['xy'], a['release']
        initial = [0] * len(xy)
        initial[d['depots'][0]] = d['initial_drones']
        tasks = {t: (int(i), int(j), float(release[t])) for t, (i, j) in enumerate(a['tasks'])}

        def distance(i, j):
            delta = xy[i].astype(float) - xy[j]
            return math.ceil(math.hypot(*delta) / d['coordinate_divisor']) / 1000

        rows = [dict(drone=k, origin=i, destination=j, task_id=None if t == -1 else t,
                     start_loading=start, service_end=end)
                for (k, i, j, t), (start, end) in zip(legs, times)]
        return _replay(initial, a['capacity'], tasks, d['speed_mps'], d['loading_seconds'], distance, rows)
    except (TypeError, ValueError, IndexError, ArithmeticError) as exc:
        return dict(passed=False, objective=0., violation=str(exc))


def _trails(initial, capacity, tasks, counts, speed, loading, distance):
    """Recover a witness by an Euler tour augmented with a virtual depot."""
    n = len(initial)
    final = initial.copy()
    active = set()
    adj = [set() for _ in initial]
    for arcs in (Counter((i, j) for i, j, _ in tasks.values()), counts):
        for (i, j), num in arcs.items():
            if num:
                final[i] -= num
                final[j] += num
                active.update((i, j))
                adj[i].add(j)
                adj[j].add(i)
    if any(not 0 <= f <= c for f, c in zip(final, capacity)):
        raise ValueError("Final parking balance")
    reached = {i for i, num in enumerate(initial) if num}
    todo = list(reached)
    while todo:
        for v in adj[todo.pop()] - reached:
            reached.add(v)
            todo.append(v)
    if active - reached:
        raise ValueError("Disconnected flights without an initial drone")
    if sum(counts.values()) + len(tasks) > 1000000:
        return None  # Do not expand unbounded counts in a graph-only submission.
    adj = [[] for _ in range(n + 1)]
    ids = defaultdict(list)
    for v, num in enumerate(initial):
        for _ in range(num):
            ids[v].append(len(adj[n]))
            adj[n].append((v, None))
        adj[v].extend([(n, None)] * final[v])
    for (i, j), num in counts.items():
        adj[i].extend([(j, None)] * num)
    for tid, (i, j, _) in tasks.items():
        adj[i].append((j, tid))
    stack, path = [(n, None)], []
    while stack:
        v = stack[-1][0]
        if adj[v]:
            stack.append(adj[v].pop())
        else:
            path.append(stack.pop())
    i, _ = path.pop()
    clock = 0.
    rows = []
    for j, tid in reversed(path):
        if i == n:
            drone = ids[j].pop()
        elif j != n:
            start = max(clock, tasks[tid][2]) if tid is not None else clock
            rows.append(dict(drone=drone, origin=i, destination=j, task_id=tid, start_loading=start))
            load = loading if tid is not None else 0
            clock = start + load + 1000 * distance(i, j) / speed + load
        i = j
    return rows


def check_primal(data, candidate, ctx):
    from field_alignment import align_variable_values
    n = len(data['nodes'])
    initial = [data['initial'][str(i)] for i in range(n)]
    capacity = [data['capacity'][str(i)] for i in range(n)]
    tasks = {t['id']: (t['origin'], t['destination'], t['ready_time']) for t in data['tasks']}
    speed, loading = data['speed_mps'], data['loading_unloading_seconds']

    def distance(i, j):
        if 'distance_km' in data:
            return data['distance_km'][str(i)][str(j)]
        coords = data['locker_coordinates']
        return math.dist(coords[str(i)], coords[str(j)])

    source = next((s for s in ('decision_values', 'variables', 'variable_values') if s in candidate), None)
    counts = None
    if source is not None:
        names = [f'empty[{i},{j}]' for i in range(n) for j in range(n) if i != j]
        values = align_variable_values(ctx, names, candidate[source], source)
        if not isinstance(values, dict):
            values = dict(zip(names, values, strict=True))
        counts = Counter()
        for i in range(n):
            for j in range(n):
                if i != j:
                    value = _real(values[f'empty[{i},{j}]'])
                    if value < -TOL or abs(value - round(value)) > TOL:
                        raise ValueError("Empty flights must be nonnegative integer counts")
                    if round(value):
                        counts[i, j] = round(value)
    args = (initial, capacity, tasks, speed, loading, distance)
    if 'schedule' in candidate:
        rows = candidate['schedule']
        if not isinstance(rows, list) or any(not isinstance(r, dict) for r in rows):
            raise ValueError("Schedule must be a list of flight records")
        result = _replay(*args, rows, counts)
    else:
        if counts is None:
            raise ValueError("Supply a schedule or the complete empty-flight count vector")
        rows = _trails(initial, capacity, tasks, counts, speed, loading, distance)
        try:
            result = _replay(*args, rows, counts) if rows is not None else None
        except ValueError:
            result = None
        if result is None:
            return dict(passed=None, check_completed=False, category='missing_schedule',
                        reason='Graph alone did not establish an executable witness. Supply schedule.')
        result['schedule_reconstructed'] = True
    result['objective_value'] = result['objective']
    for key in ('empty_distance_km', 'total_distance_km'):
        if key in candidate:
            _close(candidate[key], result['objective' if key == 'empty_distance_km' else key], key)
    return result
