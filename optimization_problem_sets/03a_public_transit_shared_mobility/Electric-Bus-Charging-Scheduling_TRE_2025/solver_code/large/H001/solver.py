import os, sys, time, json, random, math
from pathlib import Path
from bisect import bisect_left
started = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np

source, output = map(Path, sys.argv[1:])
params = json.loads(source.read_text())
with np.load(source.parent / params['data_file'], allow_pickle=False) as archive:
    data = {key: archive[key].astype(np.int64) for key in archive.files}
capacity = params['capacity']
rate = params['charge_rate']
limit = params['max_buses']
fee = params['fixed_cost']
depot = params['depot']
station = params['station']
orig = data['origin']
dest = data['destination']
travel = data['travel']
energy = data['energy']
starts = data['start']
ends = data['finish']
usage = data['use']
count = len(starts)
assert np.all(np.diff(starts) >= 0)
from_base = (energy[depot,orig] + usage).tolist()
from_site = (energy[station,orig] + usage).tolist()
to_base = energy[dest,depot].tolist()
to_site = energy[dest,station].tolist()
arrive = ends + travel[dest,station]
latest = starts - travel[station,orig]
window = np.clip(rate * (latest[None,:] - arrive[:,None]), 0, capacity).astype('uint8')
room = [row.tobytes() for row in window]
possible = ends[:,None] + travel[dest[:,None],orig] <= starts[None,:]
step = [row.tobytes() for row in np.where(possible, energy[dest[:,None],orig] + usage, 255).astype('uint8')]
bounds = data['breaks'] * rate
prices = data['price']
clock = np.arange(bounds[-1])
paid = np.r_[0, np.cumsum(prices[np.searchsorted(bounds[1:], clock, side='right')])]
charges = (paid[arrive[:,None]*rate + np.arange(capacity+1)] - paid[arrive*rate,None]).tolist()
INF = 10**8


def route_cost(route, trace=False):
    if not route:
        return 0
    size = len(route)
    costs = [fee] + [INF] * size
    if trace:
        previous = [-1] * (size+1)
    for begin, trip in enumerate(route):
        cost = costs[begin]
        if cost >= costs[size]:
            continue
        used = from_site[trip] if begin else from_base[trip]
        pos = begin + 1
        while used <= capacity:
            if pos == size:
                if used + to_base[trip] <= capacity and cost < costs[size]:
                    costs[size] = cost
                    if trace:
                        previous[size] = begin
                break
            nxt = route[pos]
            amount = used + to_site[trip]
            if amount <= room[trip][nxt]:
                candidate = cost + charges[trip][amount]
                if candidate < costs[pos]:
                    costs[pos] = candidate
                    if trace:
                        previous[pos] = begin
            used += step[trip][nxt]
            trip = nxt
            pos += 1
    if not trace:
        return costs[size]
    cuts = set()
    pos = size
    while pos:
        pos = previous[pos]
        assert pos >= 0
        if pos:
            cuts.add(pos)
    return costs[size], cuts


def export(routes):
    decisions = {name: [] for name in ('first','last','before','after','recharge')}
    total = 0
    assert sorted(trip for route in routes for trip in route) == list(range(count))
    assert len(routes) <= limit
    for route in routes:
        if not route:
            continue
        cost, cuts = route_cost(route, True)
        decisions['first'].append(route[0])
        decisions['last'].append(route[-1])
        used = from_base[route[0]]
        actual = fee
        for pos in range(1,len(route)):
            trip, nxt = route[pos-1:pos+1]
            decisions['before'].append(trip)
            decisions['after'].append(nxt)
            decisions['recharge'].append(int(pos in cuts))
            if pos in cuts:
                used += to_site[trip]
                assert used <= capacity
                start = int(arrive[trip])*rate
                stop = start + used
                assert stop <= int(latest[nxt])*rate
                actual += sum(int(price)*max(0,min(stop,int(right))-max(start,int(left))) for left,right,price in zip(bounds,bounds[1:],prices))
                used = from_site[nxt]
            else:
                assert possible[trip,nxt]
                used += int(energy[dest[trip],orig[nxt]] + usage[nxt])
            assert used <= capacity
        assert used + to_base[route[-1]] <= capacity and actual == cost
        total += actual
    temp = output.with_suffix('.temp')
    temp.write_text(json.dumps(dict(decisions=decisions, objective=total)))
    temp.replace(output)
    print(round(time.monotonic()-started,2), len(decisions['first']), sum(decisions['recharge']), total, flush=True)
    return total


def construct():
    routes = [[] for _ in range(limit)]
    values = [0]*limit
    for trip in range(count):
        best = INF
        for idx, route in enumerate(routes):
            if not route:
                score = 0
                value = fee
            else:
                last = route[-1]
                if step[last][trip] == 255 and not room[last][trip]:
                    continue
                value = route_cost(route+[trip])
                score = value-values[idx] + min(step[last][trip],from_site[trip]+to_site[last]) + 0.08*int(ends[last])
            if score < best:
                best, chosen, newval = score, idx, value
            if not route:
                break
        assert best < INF//2
        values[chosen] = newval
        routes[chosen].append(trip)
    return routes


def insert_cost(route,trip):
    pos = bisect_left(route,trip)
    if pos and step[route[pos-1]][trip] == 255 and not room[route[pos-1]][trip]:
        return INF
    if pos < len(route) and step[trip][route[pos]] == 255 and not room[trip][route[pos]]:
        return INF
    return route_cost(route[:pos]+[trip]+route[pos:])


def distribute(routes,values,target):
    from scipy.optimize import linear_sum_assignment
    trips = routes[target]
    if not trips or len(trips) >= len(routes):
        return False
    matrix = np.array([[insert_cost(route,trip)-value if idx != target else INF
                        for idx,(route,value) in enumerate(zip(routes,values))] for trip in trips])
    rows,cols = linear_sum_assignment(matrix)
    if matrix[rows,cols].sum() >= values[target]:
        return False
    for trip,col in zip(trips,cols):
        routes[col] = sorted(routes[col]+[trip])
        values[col] = route_cost(routes[col])
    routes[target] = []
    values[target] = 0
    return True


def reassign(routes,rng):
    from scipy.optimize import linear_sum_assignment
    center = rng.randrange(count)
    width = rng.choice([35,55,85,125,210,400])
    low,high = max(0,center-width//2), min(count,center+width//2)
    pieces = []
    bases = []
    for route in routes:
        left = bisect_left(route,low)
        right = bisect_left(route,high)
        if left < right and rng.random() < .47:
            left = rng.randrange(left,right)
            right = left+1
        pieces.append(route[left:right])
        bases.append(route[:left]+route[right:])
    def evaluate(base,piece):
        if not piece:
            return route_cost(base)
        if len(piece)==1:
            return insert_cost(base,piece[0])
        merged = sorted(base+piece)
        for prev,nxt in zip(merged,merged[1:]):
            if step[prev][nxt]==255 and not room[prev][nxt]:
                return INF
        return route_cost(merged)
    unique = list(dict.fromkeys(map(tuple,pieces)))
    costs = np.array([[evaluate(base,list(piece)) for piece in unique] for base in bases])
    lookup = {piece:idx for idx,piece in enumerate(unique)}
    matrix = costs[:,[lookup[tuple(piece)] for piece in pieces]]
    noise = np.random.default_rng(rng.getrandbits(32)).random(matrix.shape)/len(routes)
    rows,cols = linear_sum_assignment(matrix+noise)
    return [sorted(base+pieces[col]) for base,col in zip(bases,cols)]


def improve(routes, deadline, seed):
    rng = random.Random(seed)
    rand = rng.random
    pick = rng.randrange
    best_routes = routes.copy()
    best = export(routes)
    values = [route_cost(route) for route in routes]
    total = sum(values)
    begin = time.monotonic()
    end = min(deadline,begin+min(20,max(1,(deadline-begin)*.35)))
    cycle = 0
    saved = best
    while begin < deadline:
        active = len(routes)
        target = -1
        if cycle and active > 85:
            target = max(range(active),key=lambda idx: values[idx]-65*len(routes[idx])+rng.gauss(0,75))
        initial = 26 if not cycle else rng.uniform(3,12)
        while time.monotonic() < end:
            progress = (time.monotonic()-begin)/(end-begin)
            temp = initial*(0.24/initial)**progress
            pressure = 0 if progress > .55 else min(350,1000*progress)
            for iteration in range(5000):
                left = target if target >= 0 and rand()<.13 else pick(active)
                right = pick(active)
                if left == right:
                    continue
                first,second = routes[left],routes[right]
                if not first:
                    continue
                index = pick(len(first))
                trip = first[index]
                middle = bisect_left(second,trip)
                move = rand()
                if move < .36:
                    stop,back = index+1,middle
                elif move < .66:
                    if not second:
                        continue
                    if middle and (middle==len(second) or rand()<.5):
                        middle -= 1
                    stop,back = index+1,middle+1
                else:
                    pivot = trip-pick(95)
                    index,middle = bisect_left(first,pivot),bisect_left(second,pivot)
                    if move < .84:
                        stop,back = len(first),len(second)
                        if not index and not middle:
                            continue
                    else:
                        bound = trip+1+pick(400)
                        stop,back = bisect_left(first,bound),bisect_left(second,bound)
                if middle < back:
                    if index and step[first[index-1]][second[middle]]==255:
                        continue
                    if stop<len(first) and step[second[back-1]][first[stop]]==255:
                        continue
                if index < stop:
                    if middle and step[second[middle-1]][first[index]]==255:
                        continue
                    if back<len(second) and step[first[stop-1]][second[back]]==255:
                        continue
                other = second[:middle]+first[index:stop]+second[back:]
                value2 = route_cost(other)
                if value2 >= INF:
                    continue
                new = first[:index]+second[middle:back]+first[stop:]
                value1 = route_cost(new)
                if value1 >= INF:
                    continue
                delta = value1+value2-values[left]-values[right]
                adjusted = delta
                if left == target or right == target:
                    adjusted += pressure*(len(new)-len(first))*(1 if left==target else -1)
                if adjusted > 0 and rand() >= math.exp(-adjusted/temp):
                    continue
                routes[left],routes[right] = new,other
                values[left],values[right] = value1,value2
                total += delta
                if total < best:
                    best = total
                    best_routes = routes.copy()
            if best < saved - 300:
                saved = export(best_routes)
        routes = [route for route in best_routes if route]
        for repeat in range(8):
            if time.monotonic()+.3 >= deadline:
                break
            routes = reassign(routes,rng)
            routes = [route for route in routes if route]
        values = [route_cost(route) for route in routes]
        order = sorted(range(len(routes)),key=lambda idx: 65*len(routes[idx])-values[idx]+rng.gauss(0,70))
        for idx in order[:35]:
            if time.monotonic()+.2 >= deadline:
                break
            if distribute(routes,values,idx):
                break
        assert sum(values) <= best
        best = sum(values)
        routes = [route for route in routes if route]
        best_routes = routes.copy()
        if best < saved:
            saved = export(best_routes)
        values = [route_cost(route) for route in routes]
        total = best
        cycle += 1
        begin = time.monotonic()
        end = min(deadline,begin+rng.uniform(1.2,4.5))
    export(best_routes)


if __name__ == '__main__':
    improve(construct(), started + max(0, seconds-min(95,seconds*.12)), 1793)
