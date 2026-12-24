import os
import time
import sys
import json
import random
import itertools
from functools import lru_cache
from pathlib import Path

started = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = started + max(1, budget - min(75, max(3, budget // 12)))
for key in ['OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS']:
    os.environ[key] = '1'
import numpy as np
import gurobipy as gp

source, output = map(Path, sys.argv[1:])
config = json.loads(source.read_text())
with np.load(source.parent / config['data_file'], allow_pickle=False) as data:
    travel, demand, clock, occupied, minimum, costs, retention = (
        data[key].astype(np.int32) for key in
        ['travel', 'demand', 'clock', 'occupied', 'minimum', 'costs', 'retention'])
depot = config['customers']
fleet = config['fleet']
capacity = config['capacity']
latest = config['latest_delivery']
service = config['service']
available = fleet - occupied
waves = range(len(clock))
dist = travel.tolist()
loads = demand.tolist()
random.seed(config['seed'])
rng = np.random.default_rng(config['seed'])
environment = gp.Env(empty=True)
environment.setParam('OutputFlag', 0)
environment.setParam('Threads', 2)
environment.start()


def left():
    return deadline - time.monotonic()


@lru_cache(maxsize=180000)
def evaluate(route):
    elapsed = -service
    last = depot
    total = 0
    for customer in route:
        elapsed += service + dist[last][customer]
        total += elapsed
        last = customer
    duration = elapsed + service + dist[last][depot]
    return total, int(clock.searchsorted(duration)), elapsed, duration


def initial():
    pending = set(range(depot))
    routes = []
    radial = (travel[depot] + travel[:, depot]).tolist()
    while pending:
        first = max(pending, key=radial.__getitem__)
        pending.remove(first)
        route = (first,)
        room = capacity - loads[first]
        while room:
            next_stop = min((node for node in pending if loads[node] <= room),
                            key=lambda node: dist[route[-1]][node] + 0.35 * dist[first][node]
                            - 0.12 * radial[node] - 2 * (loads[node] == room), default=None)
            if next_stop is None:
                break
            candidate = route + (next_stop,)
            if evaluate(candidate)[2] > latest:
                break
            pending.remove(next_stop)
            route = candidate
            room -= loads[next_stop]
        routes.append(route)
    return routes


def occupation(routes):
    if not routes:
        return np.zeros(len(clock), dtype=int)
    return np.sum([clock < evaluate(route)[3] for route in routes], axis=0, dtype=int)


best = float('inf')


def export(routes, counts):
    global best
    assert sorted(itertools.chain.from_iterable(routes)) == list(range(depot))
    assert len(routes) <= available[0]
    for route in routes:
        assert route and sum(loads[node] for node in route) <= capacity
        assert evaluate(route)[2] <= latest
    assert np.all(counts >= minimum) and np.all(counts <= fleet)
    used = retention[waves, :, counts].sum(axis=0) + occupation(routes)
    assert np.all(used <= available[1:])
    current = sum(evaluate(route)[0] for route in routes)
    future = int(costs[waves, counts].sum())
    objective = current + future
    if objective < best:
        best = objective
        arcs = [(tail, head) for route in routes for tail, head in zip(route, route[1:])]
        decisions = dict(starts=[route[0] for route in routes], ends=[route[-1] for route in routes],
                         arcs=np.array(arcs).T.tolist(), dispatch=counts.tolist(), integer_error=[0.0])
        temp = output.with_suffix('.saving')
        temp.write_text(json.dumps(dict(decisions=decisions, objective=objective)))
        temp.replace(output)
        print(round(time.monotonic()-started, 2), objective, current, future, len(routes),
              occupation(routes).tolist(), counts.tolist(), flush=True)
    return objective


@lru_cache(None)
def subset_structure(size):
    masks = np.arange(1 << size, dtype=np.int32)
    bits = 1 << np.arange(size, dtype=np.int32)
    included = (masks[:, None] & bits) != 0
    layers = []
    for count in range(2, size+1):
        rows = masks[np.bitwise_count(masks) == count]
        indices = np.nonzero(included[rows])[1].reshape(-1, count).astype(np.int32)
        previous = rows[:, None] ^ bits[indices]
        layers.append((rows, indices, previous))
    return included.astype(np.int32), layers


def partitions(blocks, weight, price, split, top):
    size = len(blocks)
    included, layers = subset_structure(size)
    load = included @ np.array([sum(loads[node] for node in block) for block in blocks], np.int32)
    full = len(load)-1
    valid = (load <= capacity) & (load >= load[-1]-capacity)
    choices = np.flatnonzero(valid[:len(load)//2])
    choices = choices[choices > 0]
    if not choices.size:
        return []
    heads = [block[0] for block in blocks]
    tails = [block[-1] for block in blocks]
    lengths = np.array(list(map(len, blocks)), np.int32)
    counts = included @ lengths
    internal = np.zeros(size, np.int32)
    offset = np.zeros(size, np.int32)
    for index, block in enumerate(blocks):
        for tail, head in zip(block, block[1:]):
            internal[index] += service + dist[tail][head]
            offset[index] += internal[index]
    jump = travel[np.ix_(tails, heads)] + service + internal[:, None]
    base = travel[depot, heads]
    infinity = 10000000
    value = np.full((len(load), size), infinity, np.int32)
    duration = np.zeros_like(value)
    path = np.zeros_like(value, dtype=np.int8)
    positions = np.arange(size)
    single = 1 << positions
    duration[single, positions] = travel[tails, depot] + service + internal
    value[single, positions] = weight * duration[single, positions] + offset
    for rows, indices, previous in layers:
        keep = load[rows] <= capacity
        if not np.any(keep):
            break
        rows = rows[keep, None]
        indices = indices[keep]
        previous = previous[keep]
        factor = counts[previous]
        alternatives = value[previous] + jump[indices] * (factor + weight)[:, :, None]
        tail = alternatives.argmin(axis=2)
        value[rows, indices] = alternatives.min(axis=2) + offset[indices]
        duration[rows, indices] = duration[previous, tail] + jump[indices, tail]
        path[rows, indices] = tail
    masks = np.r_[choices, full ^ choices]
    returns = duration[masks] + base
    periods = np.searchsorted(clock, returns)
    latency = value[masks] + base * (counts[masks,None] + weight) - weight * returns
    scores = latency + price[periods]
    start = scores.argmin(axis=1)
    score = scores[np.arange(len(masks)), start]
    pairs = score[:len(choices)] + score[len(choices):]
    selected = np.argsort(pairs)[:top].tolist()
    original = (1 << split) - 1
    original = min(original, full ^ original)
    if original in choices:
        selected.append(int(choices.searchsorted(original)))
    def restore(index):
        mask = int(masks[index])
        node = int(start[index])
        route = ()
        while mask:
            route += blocks[node]
            successor = int(path[mask, node])
            mask ^= 1 << node
            node = successor
        return route
    result = []
    for index in selected:
        pair = restore(index), restore(index+len(choices))
        if all(evaluate(route)[2] <= latest for route in pair):
            result.append(pair)
    return result


def combine(first, second, weight, price, limit, top):
    blocks = [(node,) for node in first + second]
    split = len(first)
    while len(blocks) > limit:
        cut = min((index for index in range(1, len(blocks)) if index != split),
                  key=lambda index: dist[blocks[index-1][-1]][blocks[index][0]] + random.random()*6)
        blocks[cut-1:cut+1] = [blocks[cut-1]+blocks[cut]]
        split -= cut < split
    return partitions(blocks, weight, price, split, top)


def master(routes, counts, changes, radius, seconds, continuous=False):
    with gp.Model(env=environment) as model:
        model.Params.TimeLimit = max(0.05, min(seconds, left()))
        model.Params.MIPGap = 0
        kind = gp.GRB.CONTINUOUS if continuous else gp.GRB.BINARY
        by_route = [[] for route in routes]
        moves = []
        balance = [gp.LinExpr() for wave in waves]
        conservation = {}
        fleet_change = gp.LinExpr()
        for removed, added, *transfer in changes:
            old = [routes[index] for index in removed]
            delta = sum(evaluate(route)[0] for route in added)-sum(evaluate(route)[0] for route in old)
            var = model.addVar(obj=delta, vtype=kind)
            var.Start = 0
            moves.append((var, removed, added))
            fleet_change.addTerms(float(len(added)-len(removed)), var)
            if transfer and transfer[0] is None:
                for sign, group in ((1,old),(-1,added)):
                    for node in itertools.chain.from_iterable(group):
                        conservation.setdefault(node, gp.LinExpr()).addTerms(float(sign), var)
            elif transfer:
                outgoing, incoming = transfer
                conservation.setdefault(outgoing, gp.LinExpr()).addTerms(1., var)
                conservation.setdefault(incoming, gp.LinExpr()).addTerms(-1., var)
            for index in removed:
                by_route[index].append(var)
            diff = occupation(added)-occupation(old)
            for wave in np.flatnonzero(diff):
                balance[wave].addTerms(float(diff[wave]), var)
        model.addConstr(fleet_change <= int(available[0])-len(routes))
        for balance_row in conservation.values():
            model.addConstr(balance_row == 0)
        for group in by_route:
            if group:
                model.addConstr(gp.quicksum(group) <= 1)
        options = []
        for wave in waves:
            low = max(int(minimum[wave]), int(counts[wave])-radius)
            high = min(fleet, int(counts[wave])+radius)
            choices = range(low, high+1)
            variables = [model.addVar(obj=int(costs[wave, num]), vtype=kind) for num in choices]
            for num, var in zip(choices, variables):
                var.Start = int(num == counts[wave])
            model.addConstr(gp.quicksum(variables) == 1)
            options.append((choices, variables))
            for later in range(wave, len(clock)):
                coeff = retention[wave, later, low:high+1]
                if coeff.any():
                    balance[later].addTerms(coeff.tolist(), variables)
        rhs = available[1:] - occupation(routes)
        bounds = [model.addConstr(balance[wave] <= int(rhs[wave])) for wave in waves]
        model.optimize()
        if not model.SolCount:
            return routes, counts, None
        if continuous:
            center = [sum(num*var.X for num,var in zip(*option)) for option in options]
            return routes, np.rint(center).astype(int), np.array([-bound.Pi for bound in bounds])
        new_counts = np.array([next(num for num,var in zip(*option) if var.X > .5) for option in options])
        result = routes.copy()
        for var, removed, added in moves:
            if var.X > .5:
                for index in removed:
                    result[index] = None
                result.extend(added)
        return [route for route in result if route], new_counts, None


def neighbors(routes):
    members = np.array(list(itertools.chain.from_iterable(routes)))
    offsets = np.cumsum([0]+list(map(len, routes[:-1])))
    between = travel[np.ix_(members,members)]
    closest = np.minimum.reduceat(np.minimum.reduceat(between, offsets), offsets, axis=1)
    sizes = np.array(list(map(len, routes)))
    mean = np.add.reduceat(np.add.reduceat(between, offsets), offsets, axis=1)/np.outer(sizes,sizes)
    metric = closest + mean*.6 + rng.exponential(4, mean.shape)
    np.fill_diagonal(metric, np.inf)
    return np.argsort(metric, axis=1)


def cycle_moves(routes, order, price):
    target = random.choice([1, 2, 2, 3, 3, 4, 4, 5, 6])
    groups = []
    for route in routes:
        parts = [part for length in range(1, 4) for part in itertools.combinations(route, length)
                 if sum(loads[node] for node in part) == target]
        random.shuffle(parts)
        groups.append(parts[:3])
    proposals = []
    for index, route in enumerate(routes):
        for outgoing in groups[index]:
            kept = tuple(node for node in route if node not in outgoing)
            if not kept:
                continue
            base_cost, base_period, _, _ = evaluate(route)
            nearby = []
            for other in order[index, :12]:
                for incoming in groups[other]:
                    distance = sum(min(dist[node][member] for member in kept) for node in incoming)
                    nearby.append((distance+random.random()*8, incoming))
            for _, incoming in sorted(nearby)[:10]:
                best_score = float('inf')
                replacement = None
                for sequence in (incoming,) if len(incoming)==1 else (incoming, incoming[::-1]):
                    for cut in range(len(kept)+1):
                        candidate = kept[:cut]+sequence+kept[cut:]
                        cost, period, last, duration = evaluate(candidate)
                        score = cost + price[period]
                        if last <= latest and score < best_score:
                            best_score = score
                            replacement = candidate
                if replacement is not None:
                    delta = best_score-base_cost-price[base_period]
                    proposals.append((delta+random.random()*30, ((index,), (replacement,), outgoing, incoming)))
    return [move for score, move in sorted(proposals)[:1450]]


def split_moves(routes, price):
    moves = []
    for index, route in enumerate(routes):
        options = {}
        for cut in range(1, len(route)):
            for start in range(len(route)-cut+1):
                first = route[start:start+cut]
                second = route[:start]+route[start+cut:]
                for part in ((first,second),(first[::-1],second),(first,second[::-1])):
                    data = [evaluate(piece) for piece in part]
                    if max(row[2] for row in data) > latest:
                        continue
                    signature = tuple(sorted(row[1] for row in data))
                    score = sum(row[0]+price[row[1]] for row in data)
                    if signature not in options or score < options[signature][0]:
                        options[signature] = score, part
        moves.extend(((index,), part) for score,part in sorted(options.values())[:5])
    return moves


def rebuild(routes, order, price):
    seed = random.randrange(len(routes))
    indices = [seed] + list(map(int,order[seed,:random.randint(3,7)]))
    customers = tuple(node for index in indices for node in routes[index])
    columns = {}
    required = set()
    def offer(route, force=False):
        if not route or sum(loads[node] for node in route)>capacity:
            return
        cost, period, last, duration = evaluate(route)
        if last > latest:
            return
        signature = frozenset(route), period
        if signature not in columns or cost < columns[signature][0]:
            columns[signature] = cost, route
        if force:
            required.add(signature)
    for index in indices:
        route = routes[index]
        outsiders = [node for node in customers if node not in route]
        for start in range(len(route)):
            for end in range(start+1,len(route)+1):
                kept = route[:start]+route[end:]
                offer(route[start:end], True)
                offer(kept, True)
                if not kept or end-start>3:
                    continue
                for node in outsiders:
                    if sum(loads[item] for item in kept)+loads[node] > capacity:
                        continue
                    for cut in range(len(kept)+1):
                        offer(kept[:cut]+(node,)+kept[cut:])
        for node in outsiders:
            for cut in range(len(route)+1):
                offer(route[:cut]+(node,)+route[cut:], True)
    for repeat in range(300):
        route = (random.choice(customers),)
        room = capacity-loads[route[0]]
        while room:
            choices = [node for node in customers if node not in route and loads[node]<=room]
            if not choices:
                break
            node = min(choices,key=lambda node:dist[route[-1]][node]+random.random()*9)
            route += (node,)
            room -= loads[node]
            offer(route)
            offer(route[::-1])
    def priority(key):
        members, period = key
        cost, route = columns[key]
        return (key not in required, (cost+price[period])/(sum(loads[node] for node in route)+1)*random.uniform(.75,1.25))
    changes = [((index,), (), None) for index in indices]
    changes.extend(((),(columns[key][1],),None) for key in sorted(columns,key=priority)[:1580])
    return changes


def search():
    routes = initial()
    counts = minimum.copy()
    export(routes, counts)
    _, center, prices = master(routes, np.full(len(clock), 70), [], 69, 2, True)
    routes, counts, _ = master(routes, center, [], 22, 2)
    export(routes, counts)
    seen = set()
    iteration = 0
    stalled = 0
    while left() > 1:
        iteration += 1
        _, center, dual = master(routes, counts, [], 40, 1, True)
        if dual is not None:
            prices = .65*prices+.35*dual
        price = np.r_[0, np.cumsum(prices*rng.uniform(.8, 1.2, len(clock)))]
        order = neighbors(routes)
        if iteration == 1 or iteration % 7 == 0:
            changes = split_moves(routes, price)
            routes, counts, _ = master(routes, counts, changes[:1450], 15, 1.6)
            export(routes, counts)
            order = neighbors(routes)
        if iteration > 3 and iteration % 3 == 0:
            before = best
            for repeat in range(3):
                if left() < 2:
                    break
                order = neighbors(routes)
                if repeat == 0:
                    changes = cycle_moves(routes, order, price)
                else:
                    changes = rebuild(routes, order, price)
                routes, counts, _ = master(routes, counts, changes, 10, 1.2)
                if export(routes, counts) < before:
                    stalled = 0
            continue
        moves = {}
        visits = 0
        for rank in range(18):
            for first in random.sample(range(len(routes)), len(routes)):
                second = int(order[first, rank])
                lower, upper = sorted((first, second))
                pair = routes[lower], routes[upper]
                weight = random.choice([0, 2, 5, 15, 100]) if iteration > 2 else 50
                limit = 11 if iteration < 4 else random.choice([11, 12, 13, 14])
                key = (pair, weight, min(limit,sum(map(len,pair))))
                if key in seen:
                    continue
                seen.add(key)
                visits += 1
                for candidate in combine(*pair, weight, price, limit, 8):
                    for index, route in zip((lower, upper), pair):
                        for replacement in candidate:
                            if set(replacement) == set(route) and replacement != route:
                                signature = (index,), (evaluate(replacement)[1],)
                                if signature not in moves or evaluate(replacement)[0] < moves[signature][0]:
                                    moves[signature] = evaluate(replacement)[0], (replacement,)
                    signature = (lower,upper), tuple(sorted(evaluate(route)[1] for route in candidate))
                    cost = sum(evaluate(route)[0] for route in candidate)
                    if signature not in moves or cost < moves[signature][0]:
                        moves[signature] = cost, candidate
                if visits >= 180 or left() < 2:
                    break
            if visits >= 180 or left() < 2:
                break
        changes = [(indices, added) for (indices, signature), (_, added) in moves.items()]
        if len(changes) > 1500:
            random.shuffle(changes)
            changes = changes[:1500]
        before = best
        routes, counts, _ = master(routes, counts, changes, 12, 1.5)
        export(routes, counts)
        stalled = stalled + 1 if best == before else 0
        if stalled >= 35:
            seen.clear()
            stalled = 0
    if left() > .25:
        routes, counts, _ = master(routes, counts, [], 55, 10)
        export(routes, counts)


if __name__ == '__main__':
    search()
