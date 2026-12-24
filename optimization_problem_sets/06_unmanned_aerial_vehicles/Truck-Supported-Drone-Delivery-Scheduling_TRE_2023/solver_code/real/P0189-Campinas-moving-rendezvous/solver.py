import itertools
import json
import os
import sys
import time
from functools import lru_cache


INF = 10**30


class Deadline(Exception):
    pass


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    reserve = min(5.0, max(0.25, seconds * 0.05))
    end = started + max(0, seconds - reserve)
    with open(sys.argv[1], encoding='utf-8') as f:
        data = json.load(f)
    output = sys.argv[2]

    p = len(data['pads'])
    n = len(data['stops'])
    road, air = data['road'], data['air']
    due, grams, capacity = data['due'], data['grams'], data['Q']
    activate, drive, fly, late = data['cost']
    assert data['K'] == data['D'] == 2 and sum(grams) > capacity
    outs = [[air[i][p + c] for c in range(n)] for i in range(p)]
    backs = [[air[p + c][i] for c in range(n)] for i in range(p)]
    max_arc = max(max(map(max, road)), max(map(max, air)))
    full = (1 << n) - 1
    members = [tuple(c for c in range(n) if m & (1 << c)) for m in range(full + 1)]
    cardinality = [len(cs) for cs in members]
    loads = [sum(grams[c] for c in cs) for cs in members]
    partitions = [(a, full ^ a) for a in range(1, full) if a < (full ^ a)
                  and max(loads[a], loads[full ^ a]) <= capacity]
    useful = sorted({m for pair in partitions for m in pair})

    def check_clock():
        if time.monotonic() >= end:
            raise Deadline

    def materialize(plan):
        path, flights = plan
        assert len(flights) == data['D']
        assert len(path) > 2 and path[0] == path[-1] == 0
        assert len(set(path[:-1])) == len(path) - 1
        launches = [[] for _ in path]
        delivery = [[None] * len(fs) for fs in flights]
        mask = 0
        for d, fs in enumerate(flights):
            ready = 0
            for q, (i, c, j) in enumerate(fs):
                assert ready <= i < j < len(path) and 0 <= c < n
                bit = 1 << c
                assert not (mask & bit)
                mask |= bit
                ready = j
                launches[i].append((d, q, c, j))
        assert loads[mask] <= capacity
        meeting = [0] * len(path)
        recovery = [0] * len(path)
        value = activate
        for i, pad in enumerate(path):
            if i > 0:
                travel = road[path[i - 1]][pad]
                meeting[i] = max(meeting[i - 1] + travel, recovery[i])
                value += drive * travel
            for d, q, c, j in launches[i]:
                a, b = outs[pad][c], backs[path[j]][c]
                arrival = meeting[i] + a
                recovery[j] = max(recovery[j], arrival + b)
                delivery[d][q] = arrival
                value += fly * (a + b) + late * max(0, arrival - due[c])
        # With zero times for unvisited nodes, this also verifies the
        # time range needed for all of the unused-arc big-M inequalities.
        assert max(meeting) + max_arc <= data['M']
        return value, mask, {'road': path, 'flights': flights,
                             'meeting_times': meeting, 'delivery_times': delivery}

    def write(plans):
        total = 0
        covered = 0
        tours = []
        for plan in plans:
            value, mask, tour = materialize(plan)
            assert not (covered & mask)
            covered |= mask
            total += value
            tours.append(tour)
        assert covered == full and len(tours) == data['K']
        result = {
            'problem_id': 'P0189',
            'schema_version': 'benchmark.template.v1',
            'instance_sha256': '8b0c86e0005a6189d58eaa4c60d9ed66190dc0e26f8dea50f09d8c9379764533',
            'objective': total,
            'decisions': {
                'tours': tours,
                'indexing': {
                    'tours': 'List in truck group order; all groups are active.',
                    'road': 'Zero-based pads indices. The first and last 0 represent the departure and return depot records, respectively.',
                    'flights': 'Lists in drone order. Each flight is [launch road position, stops index, recovery road position], all zero-based.',
                    'meeting_times': 'Synchronization times in seconds in road position order.',
                    'delivery_times': 'Synchronization times in seconds in the same drone and flight order as flights.',
                    'implicit_records': 'Select exactly the listed truck legs and flights. Each drone rides every truck leg outside its flight intervals. Orders are zero-based ranks along the selected truck or drone path. Times and orders at unvisited nodes are zero. Earliness and lateness are the negative and positive parts, respectively, of the stated time difference.'
                }
            }
        }
        tmp = output + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(result, f, separators=(',', ':'))
        os.replace(tmp, output)
        return total

    def seed(mask):
        cs = members[mask]
        legs = max(2, (len(cs) + 1) // 2)
        path = (0, *range(1, legs), 0)
        flights = [[], []]
        for q, c in enumerate(cs):
            i = q // 2
            flights[q % 2].append((i, c, i + 1))
        return path, tuple(tuple(fs) for fs in flights)

    first = min(partitions, key=lambda ab: abs(cardinality[ab[0]] - cardinality[ab[1]]))
    best = [seed(m) for m in first]
    incumbent = write(best)
    ticks = 0

    def make_route(path):
        L = len(path) - 1
        leg = [road[a][b] for a, b in zip(path, path[1:])]
        base = [0]
        for r in leg:
            base.append(base[-1] + r)
        fixed = activate + drive * base[-1]
        cheapest = [[INF] * n for _ in path]
        earliest = [[INF] * n for _ in path]
        choices = []
        baseline_penalty = []
        for i in range(L):
            node_options, penalties = [], []
            for c in range(n):
                outbound = outs[path[i]][c]
                when = base[i] + outbound
                penalty = late * max(0, when - due[c])
                trips = []
                for j in range(i + 1, L + 1):
                    duration = outbound + backs[path[j]][c]
                    trips.append((j, duration, fly * duration))
                trips.sort(key=lambda x: (x[2], x[0]))
                node_options.append((outbound, trips))
                penalties.append(penalty)
                cheapest[i][c] = penalty + trips[0][2]
                earliest[i][c] = when
            choices.append(node_options)
            baseline_penalty.append(penalties)
        priority = [None] * L
        for i in range(L - 1, -1, -1):
            priority[i] = sorted(range(n), key=lambda c: cheapest[i + 1][c] - cheapest[i][c], reverse=True)
            for c in range(n):
                cheapest[i][c] = min(cheapest[i][c], cheapest[i + 1][c])
                earliest[i][c] = min(earliest[i][c], earliest[i + 1][c])
        lower = [[sum(row[c] for c in cs) for cs in members] for row in cheapest]
        slack = [[max(0, due[c] - row[c]) for c in range(n)] for row in earliest]

        @lru_cache(maxsize=None)
        def relaxed(mask, a, b):
            # Baseline times omit all waiting, but each drone still needs
            # a nonoverlapping sequence of flights. Always process the
            # earliest available drone; a <= b is maintained throughout.
            nonlocal ticks
            ticks += 1
            if (ticks & 2047) == 0:
                check_clock()
            if not mask:
                return 0
            count = cardinality[mask]
            slots = 2 * L - a - b
            if count > slots:
                return INF
            val = INF
            if count < slots:
                x = a + 1
                val = relaxed(mask, min(x, b), max(x, b))
                if val == lower[a][mask]:
                    return val
            for c in priority[a]:
                bit = 1 << c
                if not (mask & bit):
                    continue
                rem = mask ^ bit
                penalty = baseline_penalty[a][c]
                for j, _, fare in choices[a][c][1]:
                    price = fare + penalty
                    if price >= val:
                        break
                    if cardinality[rem] > 2 * L - j - b:
                        continue
                    price += relaxed(rem, min(j, b), max(j, b))
                    if price < val:
                        val = price
                        if val == lower[a][mask]:
                            return val
            return val

        return path, L, leg, base, fixed, lower, slack, choices, priority, relaxed

    def route_search(route, initial_mask, cutoff, update):
        nonlocal ticks
        path, L, leg, base, fixed, lower, slack, choices, priority, relaxed = route
        bound = cutoff - fixed
        if relaxed(initial_mask, 0, 0) >= bound:
            return
        flights = [[], []]

        def visit(i, d, t, mask, e0, v0, e1, v1, spent, floor):
            nonlocal ticks, bound
            ticks += 1
            if (ticks & 2047) == 0:
                check_clock()
            if spent >= bound:
                return
            if not mask:
                bound = spent
                update(fixed + spent, (path, tuple(tuple(fs) for fs in flights)))
                return
            if i == L:
                return
            if d == 0:
                if e0 == i:
                    t = max(t, v0)
                if e1 == i:
                    t = max(t, v1)
            s0 = max(i + (d == 1), e0)
            s1 = max(i, e1)
            if cardinality[mask] > 2 * L - s0 - s1:
                return
            a, b = min(s0, s1), max(s0, s1)
            lb = spent + lower[a][mask]
            if lb >= bound:
                return
            # Once incurred, truck delay cannot decrease relative to
            # the road-only baseline. Each customer may absorb some of
            # it in its due-time slack before incurring more lateness.
            delay = t - base[i]
            extra = 0
            if delay > 0 and late:
                row = slack[a]
                extra = late * sum(max(0, delay - row[c]) for c in members[mask])
                if lb + extra >= bound:
                    return
            if spent + relaxed(mask, a, b) + extra >= bound:
                return

            busy = (e0 if d == 0 else e1) > i
            interchangeable = d == 0 and e0 <= i and e1 <= i
            if not busy:
                for c in priority[i]:
                    bit = 1 << c
                    if c <= floor or not (mask & bit):
                        continue
                    outbound, trips = choices[i][c]
                    penalty = late * max(0, t + outbound - due[c])
                    remaining = mask ^ bit
                    for j, duration, fare in trips:
                        total = spent + fare + penalty
                        if total >= bound:
                            break
                        flights[d].append((i, c, j))
                        if d == 0:
                            visit(i, 1, t, remaining, j, t + duration, e1, v1,
                                  total, c if interchangeable else -1)
                        else:
                            visit(i + 1, 0, t + leg[i], remaining, e0, v0, j,
                                  t + duration, total, -1)
                        flights[d].pop()
            if d == 0 and not interchangeable:
                visit(i, 1, t, mask, e0, v0, e1, v1, spent, -1)
            else:
                visit(i + 1, 0, t + leg[i], mask, e0, v0, e1, v1, spent, -1)

        visit(0, 0, 0, initial_mask, 0, 0, 0, 0, 0, -1)

    try:
        by_mask = {m: [] for m in useful}
        for length in range(1, p):
            L = length + 1
            for mids in itertools.permutations(range(1, p), length):
                check_clock()
                route = make_route((0, *mids, 0))
                fixed, lower = route[4:6]
                for mask in useful:
                    if cardinality[mask] <= 2 * L:
                        by_mask[mask].append((fixed + lower[0][mask], route))
        for jobs in by_mask.values():
            jobs.sort(key=lambda job: job[0])
        group_lb = {mask: jobs[0][0] for mask, jobs in by_mask.items()}
        partitions.sort(key=lambda pair: (sum(group_lb[m] for m in pair),
                                           abs(cardinality[pair[0]] - cardinality[pair[1]])))

        def group_search(mask, cap, publish=None):
            found = None

            def update(value, plan):
                nonlocal cap, found
                cap, found = value, plan
                if publish is not None:
                    publish(value, plan)

            for lb, route in by_mask[mask]:
                if lb >= cap:
                    break
                check_clock()
                route_search(route, mask, cap, update)
            return cap, found

        for a, b in partitions:
            check_clock()
            if group_lb[a] + group_lb[b] >= incumbent:
                break
            if cardinality[a] > cardinality[b]:
                a, b = b, a
            va, pa = group_search(a, incumbent - group_lb[b])
            if pa is None:
                continue

            def publish(vb, pb):
                nonlocal best, incumbent
                if va + vb < incumbent:
                    best = [pa, pb]
                    incumbent = va + vb
                    assert write(best) == incumbent

            group_search(b, incumbent - va, publish)
    except Deadline:
        pass
    assert write(best) == incumbent


if __name__ == '__main__':
    main()
