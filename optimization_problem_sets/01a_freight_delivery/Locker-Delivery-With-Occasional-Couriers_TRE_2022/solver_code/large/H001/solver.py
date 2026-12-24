import os, time, sys, json, itertools, math, random, io, base64
from pathlib import Path
from functools import lru_cache

start = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + min(1800, max(0, seconds - 50))
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '2'
import numpy as np
from scipy.spatial.distance import cdist
import gurobipy as gp

source, target = sys.argv[1:]
instance = json.loads(Path(source).read_text())
with np.load(Path(source).parent / instance['data_file'], allow_pickle=False) as archive:
    data = dict(archive)
rng = random.Random(instance['seed'])
sites, homes = data['sites'], data['homes']
count = len(homes)
demand = [0] + data['demand'].tolist()
limits = data['limit'].tolist()
capacity = instance['supply_capacity']
initial = np.bincount(data['origin'], weights=data['own'], minlength=4).astype(int)
rooms = [100000] + data['room'].tolist()
available = [room - int(load) for room, load in zip(rooms, initial)]
fees = data['fee'].tolist()
origins = data['origin'].tolist()
couriers = data['courier'].tolist()
customers = (data['customer'] + 1).tolist()
links = [[] for node in demand]
for index, node in enumerate(customers):
    links[node].append(index)
for options in links:
    options.sort(key=fees.__getitem__)

def metric(points, scale, axis):
    difference = points[:, None] - points[None, :]
    directed = scale * (cdist(points, points) + np.maximum(difference, 0) @ axis)
    return (directed + directed.T) * .5

road = [metric(np.vstack((center, homes)), scale, axis).tolist()
        for center, scale, axis in zip(sites, data['cost_scale'], data['road_axis'])]
supply = metric(sites, data['supply_scale'][0], data['supply_axis'])
distance = cdist(homes, homes)
near = (distance.argsort(axis=1) + 1).tolist()
patterns = []
for size in range(1, 4):
    for order in itertools.permutations(range(1,4), size):
        if any(initial[site] and site not in order for site in range(1,4)):
            continue
        for cuts in range(1 << (size-1)):
            groups = [[]]
            for position, site in enumerate(order):
                if position and cuts & (1 << (position-1)):
                    groups.append([])
                groups[-1].append(site)
            cost = sum(supply[left,right] for group in groups for left,right in zip([0]+group,group+[0]))
            patterns.append((float(cost),groups))
patterns.sort()

def delivery(stock):
    for cost, groups in patterns:
        if all(not stock[site] or any(site in group for group in groups) for site in range(1,4)) and all(sum(stock[site] for site in group)<=capacity for group in groups):
            return cost, groups
    raise ValueError('No feasible replenishment')

def length(site, nodes):
    matrix = road[site]
    return sum(matrix[left][right] for left,right in zip((0,)+nodes,nodes+(0,)))

@lru_cache(80000)
def improve(site, nodes):
    matrix = road[site]
    path = [0,*nodes,0]
    while True:
        gain = 1e-10
        for first in range(1,len(nodes)):
            before, left = path[first-1], path[first]
            old = matrix[before][left]
            for last in range(first+1,len(nodes)+1):
                right, after = path[last], path[last+1]
                delta = old + matrix[right][after] - matrix[before][right] - matrix[left][after]
                if delta > gain:
                    gain, begin, end = delta, first, last+1
        if gain <= 1e-10:
            break
        path[begin:end] = reversed(path[begin:end])
    result = tuple(path[1:-1])
    return length(site,result), result

def route(site, nodes):
    cost, order = improve(site,tuple(nodes))
    return (cost,site,order,sum(map(demand.__getitem__,order)),-1)

def occasional(index):
    node = customers[index]
    return fees[index], origins[couriers[index]], (node,), demand[node], index

def stock_for(routes):
    stock = initial.tolist()
    for cost, site, nodes, load, index in routes:
        stock[site] += load
    return stock

def score(routes):
    return sum(row[0] for row in routes) + delivery(stock_for(routes))[0]

def export(routes):
    stock = stock_for(routes)
    supply_cost, groups = delivery(stock)
    modes, lefts, rights, chosen = [], [], [], []
    seen = []
    total = supply_cost
    for cost, site, nodes, load, index in routes:
        seen.extend(nodes)
        assert load == sum(demand[node] for node in nodes)
        if index >= 0:
            assert nodes == (customers[index],) and site == origins[couriers[index]]
            chosen.append(index)
            total += fees[index]
        else:
            assert load <= limits[site]
            for left,right in zip((0,)+nodes,nodes+(0,)):
                modes.append(site)
                lefts.append(left)
                rights.append(right)
                total += road[site][left][right]
    assert sorted(seen) == list(range(1,count+1))
    assert len(set(couriers[index] for index in chosen)) == len(chosen)
    assert all(stock[site] <= rooms[site] for site in range(1,4))
    arcs = np.zeros((4,4))
    cargo = np.zeros_like(arcs)
    for group in groups:
        remaining = sum(stock[site] for site in group)
        assert remaining <= capacity
        for left,right in zip([0]+group,group+[0]):
            arcs[left,right] = 1
            cargo[left,right] = remaining
            if right:
                remaining -= stock[right]
        assert remaining == 0
    off = ~np.eye(4,dtype=bool)
    assert abs(total-score(routes))<1e-7
    buffer = io.BytesIO()
    np.savez_compressed(buffer, mode=np.array(modes,np.int64),left=np.array(lefts,np.int32),
        right=np.array(rights,np.int32),courier_link=np.array(chosen,np.int64),
        supplied=arcs.sum(axis=0)[1:], stock=np.array(stock[1:],float),supply_arc=arcs[off],
        supply_cargo=cargo[off],integer_error=np.zeros(1))
    Path(target+'.tmp').write_text(json.dumps(dict(objective=total,npz_base64=base64.b64encode(buffer.getvalue()).decode())))
    os.replace(target+'.tmp',target)
    print(round(time.monotonic()-start,2),round(total,6),stock,len(routes),len(chosen),flush=True)

def construct():
    remaining = set(range(1,count+1))
    space = available.copy()
    routes = []
    priority = sorted(remaining,key=lambda node:min(road[site][0][node]/limits[site] for site in range(4)),reverse=True)
    for seed in priority:
        if seed not in remaining:
            continue
        site = min((site for site in range(4) if space[site]>=limits[site]),key=lambda site:(road[site][0][seed]+road[site][seed][0])/limits[site])
        nodes = [seed]
        remaining.remove(seed)
        free = limits[site]-demand[seed]
        while free:
            candidate = next((node for node in near[nodes[-1]-1] if node in remaining and demand[node]<=free),None)
            if candidate is None:
                break
            nodes.append(candidate)
            remaining.remove(candidate)
            free -= demand[candidate]
        routes.append(route(site,nodes))
        space[site] -= routes[-1][3]
    return routes

pool = {}
def remember(rows):
    for row in rows:
        if row[4] < 0:
            key = tuple(sorted(row[2]))
            if key not in pool or row[0] < pool[key][0]:
                pool[key] = row

def rebuild(current):
    seed = rng.randrange(1,count+1)
    owner = {node:idx for idx,row in enumerate(current) for node in row[2]}
    indices = list(dict.fromkeys(owner[node] for node in near[seed-1]))[:rng.randint(3,9)]
    selected = set(indices)
    fixed = [row for idx,row in enumerate(current) if idx not in selected]
    space = [room-load for room,load in zip(rooms,stock_for(fixed))]
    used = {couriers[row[4]] for row in fixed if row[4]>=0}
    removed = set(near[seed-1][:rng.randint(3,30)])
    if rng.random()<.55:
        removed.update(current[rng.choice(indices)][2])
    pending, active = [], []
    for idx in indices:
        cost, site, nodes, load, index = current[idx]
        if index >= 0:
            pending.extend(nodes)
            continue
        if rng.random()<.42:
            begin = rng.randrange(len(nodes))
            removed.update(nodes[begin:begin+rng.randint(1,6)])
        rest = [node for node in nodes if node not in removed]
        pending.extend(node for node in nodes if node in removed)
        if rest:
            load = sum(demand[node] for node in rest)
            space[site] -= load
            active.append([site,[0,*rest,0],load])
    rng.shuffle(pending)
    choice = rng.random()
    if choice<.33:
        pending.sort(key=demand.__getitem__,reverse=True)
    elif choice<.66:
        pending.sort(key=lambda node:road[0][0][node],reverse=True)
    new = []
    noise = rng.random()**3*.06
    for node in pending:
        quantity = demand[node]
        best = math.inf
        for trip in active:
            site, path, load = trip
            if quantity+load>limits[site] or quantity>space[site]:
                continue
            matrix = road[site]
            outgoing = matrix[node]
            bias = rng.random()*noise
            for pos in range(1,len(path)):
                incoming = matrix[path[pos-1]]
                right = path[pos]
                change = incoming[node]+outgoing[right]-incoming[right]+bias
                if change<best:
                    best, dest, slot = change, trip, pos
        for site in range(4):
            if quantity<=space[site]:
                change = road[site][0][node]+road[site][node][0]+rng.random()*noise
                if change<best:
                    best, dest, slot = change, [site,[0,0],0], 1
        for index in links[node]:
            if fees[index]>=best:
                break
            courier = couriers[index]
            if courier not in used and quantity<=space[origins[courier]]:
                best, dest, slot = fees[index], None, index
                break
        if dest is None:
            new.append(occasional(slot))
            used.add(couriers[slot])
            space[new[-1][1]] -= quantity
        else:
            if not dest[2]:
                active.append(dest)
            dest[1].insert(slot,node)
            dest[2] += quantity
            space[dest[0]] -= quantity
    rng.shuffle(active)
    for site,path,load in active:
        space[site] += load
        nodes = tuple(path[1:-1])
        options = [other for other in range(4) if load<=limits[other] and load<=space[other]]
        site = min(options,key=lambda other:length(other,nodes))
        space[site] -= load
        new.append(route(site,nodes))
    remember(new)
    return fixed+new

@lru_cache(12000)
def segments(row):
    cost, site, nodes, load, index = row
    matrix = road[site]
    path = (0,)+nodes+(0,)
    options = [(0,0,0,0.0)]
    for first in range(len(nodes)):
        weight = 0
        removed = 0.0
        for end in range(first+1,min(len(nodes),first+5)+1):
            weight += demand[path[end]]
            removed += matrix[path[end-1]][path[end]]
            saving = removed + matrix[path[end]][path[end+1]] - matrix[path[first]][path[end+1]]
            options.append((first,end,weight,saving))
    return options

def insert_piece(site, rest, piece):
    if not piece:
        return rest
    matrix = road[site]
    path = (0,)+rest+(0,)
    best = math.inf
    for orient in (piece,piece[::-1]):
        for pos, (left,right) in enumerate(zip(path,path[1:])):
            delta = matrix[left][orient[0]]+matrix[orient[-1]][right]-matrix[left][right]
            if delta<best:
                best, position, chosen = delta, pos, orient
    return rest[:position]+chosen+rest[position:]

def exchange(current):
    owner = {node:idx for idx,row in enumerate(current) if row[4]<0 for node in row[2]}
    seed = rng.choice(list(owner))
    first = owner[seed]
    neighbors = []
    for node in near[seed-1]:
        other = owner.get(node,first)
        if other!=first and other not in neighbors:
            neighbors.append(other)
            if len(neighbors)==4:
                break
    second = rng.choice(neighbors[:rng.randint(1,4)])
    left, right = current[first],current[second]
    stock = stock_for(current)
    lower = left[3]-limits[left[1]]
    upper = limits[right[1]]-right[3]
    if left[1]!=right[1]:
        lower = max(lower,stock[left[1]]-rooms[left[1]])
        upper = min(upper,rooms[right[1]]-stock[right[1]])
    options = segments(right)
    feasible = {}
    best = math.inf
    chosen = None
    generated = []
    for begin,end,weight,saving in rng.sample(segments(left),min(12,len(segments(left)))):
        if weight not in feasible:
            feasible[weight] = [part for part in options if lower<=weight-part[2]<=upper]
        matches = feasible[weight]
        if not matches:
            continue
        for start_pos,stop,amount,_ in rng.sample(matches,min(3,len(matches))):
            if not weight and not amount:
                continue
            new_left = insert_piece(left[1],left[2][:begin]+left[2][end:],right[2][start_pos:stop])
            new_right = insert_piece(right[1],right[2][:start_pos]+right[2][stop:],left[2][begin:end])
            estimate = length(left[1],new_left)+length(right[1],new_right)
            if estimate>left[0]+right[0]+.24 and chosen is not None:
                continue
            rows = [route(site,nodes) for site,nodes in ((left[1],new_left),(right[1],new_right)) if nodes]
            generated.extend(rows)
            cost = sum(row[0] for row in rows)
            if cost<best:
                best,chosen = cost,rows
    remember(generated)
    if chosen is None:
        return current
    return [row for idx,row in enumerate(current) if idx not in (first,second)]+chosen

def recombine(current):
    seed = rng.randrange(1,count+1)
    owner = {node:idx for idx,row in enumerate(current) for node in row[2]}
    region = set(list(dict.fromkeys(owner[node] for node in near[seed-1]))[:rng.randint(10,24)])
    fixed = [row for idx,row in enumerate(current) if idx not in region]
    local = [current[idx] for idx in region]
    nodes = {node for row in local for node in row[2]}
    used = {couriers[row[4]] for row in fixed if row[4]>=0}
    candidates = list(local)
    for node in nodes:
        for index in links[node][:2]:
            if couriers[index] not in used and fees[index]<.32:
                candidates.append(occasional(index))
    available_rows = [row for key,row in pool.items() if nodes.issuperset(key)]
    rng.shuffle(available_rows)
    candidates.extend(available_rows[:max(0,1560-len(candidates))])
    for row in local+available_rows[:100]:
        if row[4]>=0:
            continue
        for site in range(4):
            if site!=row[1] and row[3]<=limits[site] and length(site,row[2])<row[0]+.45:
                candidates.append(route(site,row[2]))
    candidates = list(dict.fromkeys(candidates))[:1900]
    base = stock_for(fixed)
    with gp.Model(env=environment) as model:
        model.Params.Threads = 2
        model.Params.TimeLimit = .45
        select = model.addVars(len(candidates),vtype='B')
        cover = {node:[] for node in nodes}
        loads = [[] for site in sites]
        drivers = {}
        for idx,(cost,site,order,load,index) in enumerate(candidates):
            var = select[idx]
            var.Start = int(idx<len(local))
            var.Obj = cost
            for node in order:
                cover[node].append(var)
            loads[site].append(load*var)
            if index>=0:
                drivers.setdefault(couriers[index],[]).append(var)
        for options in cover.values():
            model.addConstr(gp.quicksum(options)==1)
        for options in drivers.values():
            model.addConstr(gp.quicksum(options)<=1)
        stock = [base[site]+gp.quicksum(loads[site]) for site in range(4)]
        for site in range(1,4):
            model.addConstr(stock[site]<=rooms[site])
        choices = []
        seen = set()
        for cost,groups in patterns:
            key = frozenset(frozenset(group) for group in groups)
            if key in seen:
                continue
            seen.add(key)
            flag = model.addVar(vtype='B',obj=cost)
            choices.append(flag)
            for group in groups:
                model.addConstr(gp.quicksum(stock[site] for site in group)<=capacity+2000*(1-flag))
            for site in range(1,4):
                if not any(site in group for group in groups):
                    model.addConstr(stock[site]<=2000*(1-flag))
        model.addConstr(gp.quicksum(choices)==1)
        model.optimize()
        if model.SolCount:
            return fixed+[row for idx,row in enumerate(candidates) if select[idx].X>.5]
    return current

best_routes = current = construct()
best_score = value = score(current)
remember(current)
export(current)
environment = gp.Env(empty=True)
environment.setParam('OutputFlag',0)
environment.start()
iteration = 0
last_save = start
while time.monotonic()<deadline:
    iteration += 1
    phase = (iteration%5000)/5000
    temperature = .032 * (.04**phase)
    if iteration%240==0:
        candidate = recombine(current)
    elif iteration%3==0:
        candidate = exchange(current)
    else:
        candidate = rebuild(current)
    trial = score(candidate)
    if trial < value or rng.random()<math.exp((value-trial)/temperature):
        current, value = candidate, trial
        if value<best_score-1e-9:
            best_routes, best_score = current, value
            if time.monotonic()-last_save>8:
                export(best_routes)
                last_save = time.monotonic()
    if iteration%5000==0:
        current,value = best_routes,best_score
        if len(pool)>30000:
            pool = dict(list(pool.items())[-16000:])
            remember(current)
export(best_routes)
print('iterations',iteration)
