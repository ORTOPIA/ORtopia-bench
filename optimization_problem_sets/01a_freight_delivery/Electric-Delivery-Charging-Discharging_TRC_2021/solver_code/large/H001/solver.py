"""Solve 2-car H001 charging routes. Requires Python >= 3.10, NumPy."""

import sys, json, io, base64
import numpy as np
from pathlib import Path
from collections import deque


def read_instance(path):
    global n, connector, network, link, early, late, quantity, picks, metadata, data, neighbors
    metadata = json.loads(Path(path).read_bytes())
    with np.load(Path(path).with_name(metadata["data_file"]), allow_pickle=False) as arr:
        data = dict(arr)
    n = int(metadata["customers"])
    connector = n + 6
    assert (n, metadata["stations"], metadata["fleet"], metadata["periods"]) == (1020, 6, 2, 150)
    network = data["energy"]
    link = (network == 2) & (data["travel"] == 2)
    early = data["early"].tolist()
    late = data["late"].tolist()
    quantity = data["quantity"].tolist()
    neighbors = [set(np.flatnonzero(row[:n]).tolist()) for row in link]
    picks = [set(np.flatnonzero(row[n : n + 6]).tolist()) for row in link]


def pattern():
    # Search in a time-decomposed neighborhood from aggregate sale pricing.
    # The block sizes and time budgets leave customer assignments, station order,
    # path feasibility, vehicle loads and period trades to the search below.
    lengths = [[244, 32, 106, 12, 39, 26, 43], [239, 32, 106, 26, 46, 26, 43]]
    departures = [[0, 56, 64, 98, 118, 135, 142], [0, 56, 64, 101, 117, 135, 142]]
    return [[(t * 20, m) for t, m in zip(times, plan)] for plan, times in zip(lengths, departures)]


def fringes(seed):
    # Grow the time-critical extremes in order of available frontier.
    import random

    rng = random.Random(seed)
    route = pattern()
    pool = set(range(n))
    used = [set(), set()]
    ends = [{}, {}]
    front = [[], []]

    def prefix():
        for h in range(23):
            for v in (0, 1):
                i = front[v][-1] if h else connector
                can = [
                    m
                    for m in neighbors[i] & pool
                    if early[m] <= 3 * h + 3 and len(neighbors[m] & pool) > 2
                ]
                can = [
                    m
                    for m in can
                    if any(early[w] <= 3 * h + 6 and w != m for w in neighbors[m] & pool)
                ]
                if not can:
                    return False
                cand = min(
                    can,
                    key=lambda t: (early[t] + rng.random() * 6 - 0.07 * len(neighbors[t] & pool)),
                )
                if 0 < h < 7 and cand in neighbors[connector] and early[cand] <= 3:
                    return False
                front[v].append(cand)
                pool.remove(cand)
        return True

    if not prefix():
        return None
    for leg in [6, 5]:
        # Need disjoint reverse chains with exactly one station at each end.
        paths = [[], []]
        starts = [connector + 1, connector + 1] if leg == 6 else [ends[v][6][0] for v in (0, 1)]
        top, m = route[0][leg]
        budget = [2500]
        if leg == 6:
            beam = [((starts[0],), (starts[1],), frozenset())]
            for h in range(20):
                candidates = {}
                t = top + 3 * m - 1 - 3 * h
                for u0, u1, up in beam:
                    p0 = [i for i in (neighbors[u0[-1]] & pool) - up if late[i] >= t]
                    p1 = [i for i in (neighbors[u1[-1]] & pool) - up if late[i] >= t]
                    for j in p0:
                        for i in p1:
                            if i == j:
                                continue
                            paths0 = up | {i, j}
                            sig = (j, i, paths0)
                            if sig in candidates:
                                continue
                            a = {w for w in (neighbors[j] & pool) - paths0 if late[w] >= t - 3}
                            b = {w for w in (neighbors[i] & pool) - paths0 if late[w] >= t - 3}
                            if not a or not b or len(a | b) < 2:
                                continue
                            score = 5 * min(6, len(a), len(b)) + 0.7 * len(a | b) + 9 * rng.random()
                            candidates[sig] = (score, rng.random(), (u0 + (j,), u1 + (i,), paths0))
                if not candidates:
                    return None
                beam = [y for _, _, y in sorted(candidates.values(), reverse=True)[:46]]
            a0, b0, used_nodes = beam[0]
            paths = [list(a0[1:]), list(b0[1:])]
            pool -= used_nodes

        def fill():
            if not budget[0]:
                return False
            options = []
            for car in (0, 1):
                left = m - len(paths[car])
                if left == 0:
                    continue
                cur = paths[car][-1] if paths[car] else starts[car]
                t = top + 3 * left - 1
                cand = [i for i in (neighbors[cur] & pool) if late[i] >= t]
                if left == 1:
                    cand = [i for i in cand if picks[i] - used[car]]
                if not cand:
                    return False
                options.append((len(cand), car, cand, left, t))
            if not options:
                return True
            num, v, cand, left, t = min(options)

            def score(i):
                if left == 1:
                    return -len(picks[i] - used[v])
                remain = [w for w in neighbors[i] & pool if late[w] >= t - 3]
                if left == 2:
                    remain = [w for w in remain if picks[w] - used[v]]
                return (
                    -2.2 * len(remain) + rng.random() * 9 + 0.015 * (late[i] - t) if remain else 1e6
                )

            order = sorted((score(i), i) for i in cand)
            for val, i in order:
                if budget[0] <= 0 or val >= 1e6:
                    break
                budget[0] -= 1
                paths[v].append(i)
                pool.remove(i)
                if fill():
                    return True
                paths[v].pop()
                pool.add(i)
            return False

        if not fill():
            return None
        for v in (0, 1):
            st = rng.choice(sorted(picks[paths[v][-1]] - used[v]))
            used[v].add(st)
            ends[v][leg] = [n + st] + paths[v][::-1] + [starts[v]]
    return front, ends, pool, rng


def assemble(seed):
    x = fringes(seed)
    if x is None:
        return None
    front, tail, pool, rng = x
    target = pattern()
    blocks = []
    sizes = []
    stops = []

    def walk(u, dst, m):
        # favor high unserved neighborhood density
        path = [u]
        while len(path) < m - 12:
            cand = neighbors[path[-1]] & pool
            if not cand:
                break
            dest = max(cand, key=lambda y: len(neighbors[y] & pool) + rng.random() * 14)
            path.append(dest)
            pool.remove(dest)
        while path:
            initial = path[-1]
            queue = deque([initial])
            parent = {initial: None}
            while queue:
                source = queue.popleft()
                if link[source, dst]:
                    words = []
                    while source != initial:
                        words.append(source)
                        source = parent[source]
                    if len(words) + len(path) <= m + 1:
                        pool.difference_update(words)
                        return path + words[::-1] + [dst]
                    break
                for other in neighbors[source] & pool:
                    if other not in parent:
                        parent[other] = source
                        queue.append(other)
            if len(path) == 1:
                return None
            pool.add(path.pop())
        return None

    for v in range(2):
        st = [s for s in range(n, n + 6) if s not in [tail[v][6][0], tail[v][5][0]]]
        rng.shuffle(st)
        stops.append([connector] + st + [tail[v][5][0], tail[v][6][0], connector + 1])
        for leg in range(5):
            M = target[v][leg][1] - (len(front[v]) if leg == 0 else 0)
            sizes.append(M)
            blocks.append((front[v][-1] if not leg else stops[v][leg], stops[v][leg + 1]))
    order = [i for i in range(10) if i % 5]
    rng.shuffle(order)
    for idx in order + [0, 5]:
        s, t = blocks[idx]
        m = sizes[idx]
        w = walk(s, t, m if idx not in (0, 5) else m // 3)
        if w is None:
            return None
        blocks[idx] = w

    def edges():
        return np.array(
            [
                (j, p, u, v)
                for j, block in enumerate(blocks)
                for p, (u, v) in enumerate(zip(block, block[1:]))
            ],
            dtype="i8",
        ).T

    def place():
        idx, pos, left, right = edges()
        items = np.array(list(pool))
        adj = link[items[:, None], left] & link[items[:, None], right]
        rank = np.argsort(adj.sum(axis=1))
        vacant = np.array([len(blocks[j]) < sizes[j] + 2 for j in idx])
        for at in rank:
            node = int(items[at])
            options = np.flatnonzero(adj[at] & vacant)
            if not len(options):
                continue
            k = rng.choice(options.tolist())
            blocks[idx[k]].insert(pos[k] + 1, node)
            pool.remove(node)
            return True
        return False

    while pool and place():
        pass

    def extend():
        idx, pos, left, right = edges()
        holes = {j for j, b in enumerate(blocks) if len(b) < sizes[j] + 2}
        roots = sorted(pool)
        rng.shuffle(roots)
        parent = dict.fromkeys(roots)
        queue = deque(roots)
        visited = set()
        while queue:
            node = queue.popleft()
            for k in np.flatnonzero(link[node, left] & link[node, right]):
                b, p = int(idx[k]), int(pos[k]) + 1
                if b in holes:
                    blocks[b].insert(p, node)
                    while parent[node] is not None:
                        prev, g, loc = parent[node]
                        blocks[g].insert(loc, prev)
                        blocks[g].remove(node)
                        node = prev
                    pool.remove(node)
                    return True
                if b in visited or parent[node] and b == parent[node][1]:
                    continue
                visited.add(b)
                block = blocks[b]
                for c in range(1, len(block) - 1):
                    y = block[c]
                    if c in (p, p - 1) or y in parent or not link[block[c - 1], block[c + 1]]:
                        continue
                    parent[y] = (node, b, p)
                    queue.append(y)
        return False

    while pool and extend():
        pass
    if pool:
        return None
    routes = []
    for v in range(2):
        series = front[v].copy()
        for leg in range(5):
            series.extend(blocks[5 * v + leg][1:])
        for leg in (5, 6):
            series.extend(tail[v][leg][1:])
        routes.append(series)
    return routes


def decode(routes, trades):
    K = 2
    A = np.broadcast_to(np.maximum(data["early"], 0), (K, n + 8)).astype(float, copy=True)
    B = np.zeros_like(A)
    C = np.zeros_like(A)
    arcs = []
    value = 0
    for v in range(K):
        t = 0
        b = metadata["battery"]
        q = metadata["capacity"]
        u = connector
        for w in routes[v] + [None]:
            t = max(t, early[u])
            assert t <= late[u], (v, u, w, t, late[u])
            A[v, u] = t
            B[v, u] = b
            C[v, u] = q
            if u >= n:
                ev = sorted(
                    (h, mode)
                    for mode, tab in enumerate(trades)
                    for l, i, h in tab
                    if l == v and n + i == u
                )
                charged = 0
                sold = 0
                initial = b
                for h, mode in ev:
                    assert t <= 20 * h
                    t = (h + 1) * 20
                    if mode:
                        b -= 20
                        sold += 20
                        value -= int(data["sell"][h])
                    else:
                        b += 20
                        charged += 20
                        value += int(data["buy"][h])
                    assert charged <= 890 - initial and sold <= initial
            if w is not None:
                q -= quantity[u]
                b -= int(network[u, w])
                assert min(q, b) >= 0
                t += int(data["travel"][u, w]) + int(data["service"][u])
                arcs.append([v, u, w])
                u = w
        value += 3 * (890 - b)
    assert sorted(j for _, i, j in arcs if j < n) == list(range(n))
    arr = dict(
        arrival=A,
        battery=B,
        cargo=C,
        arcs=np.asarray(arcs, dtype="i8").T,
        charge=np.asarray(trades[0], dtype="i8").T,
        discharge=np.asarray(trades[1], dtype="i8").T,
        integer_error=np.zeros(1),
    )
    buf = io.BytesIO()
    np.savez_compressed(buf, **arr)
    return dict(npz_base64=base64.b64encode(buf.getvalue()).decode("ascii")), value


def trade_cost(vehicle, route):
    path = [connector] + route
    points = [q for q, j in enumerate(path) if j >= n]
    starts = pattern()[vehicle]
    states = {890: (0, [])}
    buy, sell = data["buy"].tolist(), data["sell"].tolist()
    for leg, (i, j) in enumerate(zip(points, points[1:])):
        edges = np.asarray(path[i : j + 1])
        assert j - i - 1 == starts[leg][1]
        spent = int(network[edges[:-1], edges[1:]].sum())
        start = starts[leg][0]
        t = start
        for u, v in zip(edges, edges[1:]):
            t = max(early[v], t + int(data["service"][u]) + int(data["travel"][u, v]))
        lo = (t + 19) // 20
        hi = starts[leg + 1][0] // 20 if leg + 1 < len(starts) else 150
        # Whole-stop purchasing and selling caps use the arrival level.
        # For any admissible pair of counts every partial-period SOC is in range too.
        assert lo <= hi
        next_states = {}
        ranked = {(0, 0): (0, [])}
        for h in range(lo, hi):
            new = dict(ranked)
            for (p, s), (cost, events) in ranked.items():
                for mode, price in [(0, buy[h]), (1, -sell[h])]:
                    xy = (p + 1 - mode, s + mode)
                    if xy not in new or cost + price < new[xy][0]:
                        new[xy] = (cost + price, events + [(mode, vehicle, int(edges[-1]) - n, h)])
            ranked = new
        for b, (value, prior) in states.items():
            b -= spent
            if b < 0:
                continue
            for (p, s), (cost, events) in ranked.items():
                if p * 20 > 890 - b or s * 20 > b:
                    continue
                to = b + (p - s) * 20
                if to not in next_states or value + cost < next_states[to][0]:
                    next_states[to] = (value + cost, prior + events)
        states = next_states
    return min((value + 3 * (890 - b), events) for b, (value, events) in states.items())


def main(src, dst):
    read_instance(src)
    for seed in (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11):
        routes = assemble(seed)
        if routes is None:
            continue
        trades = [[], []]
        total = 0
        for v in range(2):
            cost, events = trade_cost(v, routes[v])
            total += cost
            for mode, car, loc, h in events:
                trades[mode].append((car, loc, h))
        try:
            packet, value = decode(routes, trades)
        except AssertionError:
            continue
        assert value == total
        Path(dst).write_text(json.dumps(packet), encoding="utf8")
        return
    raise RuntimeError("No complete routes for this instance")


if __name__ == "__main__":
    main(*sys.argv[1:])
