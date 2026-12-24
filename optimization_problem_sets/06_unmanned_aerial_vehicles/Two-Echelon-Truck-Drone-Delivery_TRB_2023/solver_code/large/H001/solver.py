import os
import time
started = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
end = started + max(0, budget - min(35, max(2, budget * .08)))
for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'
import sys
import json
import io
import base64
import random
import math
from pathlib import Path
from functools import lru_cache
import numpy as np

source, output = sys.argv[1:]
params = json.loads(Path(source).read_text())
with np.load(Path(source).with_name(params['data_file']), allow_pickle=False) as archive:
    data = dict(archive)
n = params['customers']
eligible = params['eligible']
fleet = params['trucks']
inventory = params['drones']
capacity = params['capacity']
equipment = params['drone_weight']
launch = params['launch_time']
road = data['road'].astype(int).tolist()
air = data['air'].astype(int).tolist()
demand = [0] + data['q'].tolist()
service = [0] + data['service'].tolist()
delivery = [0] + data['drone_service'].tolist()
limits = data['deadlines'].tolist()
energy = [[False]*(eligible+1)] + [[False]+row for row in data['energy_ok'].tolist()]
customers = list(range(1,n+1))
neighbors = [sorted((other for other in customers if other != node), key=lambda other: road[node][other]+road[other][node]) for node in range(n+1)]
random.seed(params['seed'])
choice = random.choice
rnd = random.random
rand = random.randrange
now = time.monotonic

@lru_cache(120000)
def group_info(group):
    stop = group[0]
    weight = demand[stop]
    times = []
    for child in group[1:]:
        if child > eligible or not energy[stop][child]:
            return None
        weight += demand[child]
        times.append(launch+air[stop][child]+delivery[child]+air[child][stop])
    total = sum(times)
    split = max((mask for mask in range(1<<len(times)) if sum(duration for bit,duration in enumerate(times) if mask>>bit&1)*2 <= total), key=lambda mask:sum(duration for bit,duration in enumerate(times) if mask>>bit&1)) if times else 0
    shorter = sum(duration for bit,duration in enumerate(times) if split>>bit&1)
    return weight, max(service[stop],total), max(service[stop],total-shorter), split

@lru_cache(180000)
def evaluate(route):
    previous = weight = first = second = used = 0
    for group in route:
        info = group_info(group)
        if info is None:
            return None
        stop = group[0]
        weight += info[0]
        drive = road[previous][stop]
        first += drive+info[1]
        second += drive+info[2]
        if len(group)>1:
            used = 1
        previous = stop
    first += road[previous][0]
    second += road[previous][0]
    return weight+used*equipment, first, second, used

def schedule(route, count, arrays=None, truck=0):
    previous = clock = load = 0
    for group in route:
        stop = group[0]
        info = group_info(group)
        clock += road[previous][stop]
        if clock > limits[stop]:
            return False
        duration = info[max(1,count)]
        load += info[0]
        if arrays is not None:
            arrays['x'][truck,previous*n + stop - (stop>previous)] = 1
            arrays['arrival'][stop] = clock
            arrays['dwell'][stop-1] = duration
            arrays['omega'][truck,stop-1] = info[0]
            arrays['h'][truck,stop-1] = len(group)>1
        free = [clock]*count
        last = [stop]*count
        for bit, child in enumerate(group[1:]):
            drone = (info[3]>>bit)&1 if count==2 else 0
            arrival = free[drone]+launch+air[stop][child]
            if arrival>limits[child]:
                return False
            free[drone] = arrival+delivery[child]+air[child][stop]
            assert free[drone]<=clock+duration
            if arrays is not None:
                arrays['arrival'][child] = arrival
                arrays['u'][stop-1,child-1] = 1
                arrays['z'][last[drone]-1,child-1] = 1
            last[drone] = child
        clock += duration
        previous = stop
    clock += road[previous][0]
    if arrays is not None:
        arrays['x'][truck,previous*n] = 1
        arrays['arrival'][0] = max(clock,arrays['arrival'][0])
    return clock<=limits[0] and load+equipment*count<=capacity

def export(solution):
    arrays = dict(x=np.zeros((fleet,n*(n+1)),bool), y=np.zeros((fleet,inventory),bool), h=np.zeros((fleet,n),bool), u=np.zeros((n,eligible),bool), z=np.zeros((n,eligible),bool), omega=np.zeros((fleet,n)), arrival=np.zeros(n+1), dwell=np.zeros(n))
    assert sorted(node for route,count in solution for group in route for node in group)==customers
    assigned = 0
    for truck,(route,count) in enumerate(solution):
        arrays['y'][truck,assigned:assigned+count] = 1
        assigned += count
        valid = schedule(route,count,arrays,truck)
        assert valid
    assert assigned<=inventory
    arcs = data['road'][~np.eye(n+1,dtype=bool)]
    objective = float(arrays['x'].sum(axis=0)@arcs+arrays['dwell'].sum())
    assert objective==sum(evaluate(route)[max(1,count)] for route,count in solution)
    buffer = io.BytesIO()
    np.savez_compressed(buffer,**arrays)
    temp = output+'.tmp'
    Path(temp).write_text(json.dumps(dict(objective=objective,npz_base64=base64.b64encode(buffer.getvalue()).decode())))
    os.replace(temp,output)
    print('incumbent',objective,'trucks',len(solution),'drones',assigned,'dispatches',arrays['u'].sum(),'elapsed',round(now()-started,2),flush=True)

pool = {}
best_cost = float('inf')
best = []
def record(route, info):
    if not route or info[0]>capacity:
        return
    nodes = tuple(sorted(node for group in route for node in group))
    for count in (info[3],2):
        if count==2 and (info[1]==info[2] or info[0]+equipment>capacity):
            break
        cost = info[max(1,count)]
        key = nodes,count
        if key not in pool or pool[key][0]>cost:
            if cost<=min_limit or schedule(route,count):
                pool[key] = (cost,route)

min_limit = min(limits)
def consider(routes):
    global best_cost,best
    options = []
    savings = []
    total = used = 0
    for route in routes:
        if not route:
            continue
        load,first,second,count = evaluate(route)
        if load>capacity:
            return
        total += first
        used += count
        if second<first and load+equipment<=capacity:
            savings.append((first-second,len(options)))
        options.append((route,count))
    if used>inventory or len(options)>fleet:
        return
    for gain,index in sorted(savings,reverse=True)[:inventory-used]:
        total -= gain
        options[index] = (options[index][0],2)
    if total<best_cost and all(schedule(route,count) for route,count in options):
        best_cost,best = total,options
        for route,count in best:
            record(route,evaluate(route))
        export(best)

def initial(offset):
    coords = data['coords']-data['coords'][0]
    angle = np.arctan2(coords[:,1],coords[:,0])
    order = sorted(customers,key=lambda node:(angle[node]+offset)%(2*math.pi))
    routes = []
    route = ()
    for node in order:
        options = [route[:index]+((node,),)+route[index:] for index in range(len(route)+1)]
        candidate = min(options,key=lambda item:evaluate(item)[1])
        if evaluate(candidate)[0]>capacity or evaluate(candidate)[1]>min_limit:
            routes.append(route)
            route = ((node,),)
        else:
            route = candidate
    return routes+[route]

def replace(route,index,group):
    return route[:index]+(group,)+route[index+1:]

def substitute(group,position,node):
    return group[:position]+(node,)+group[position+1:]

def change(routes,location):
    node = choice(customers)
    other = neighbors[node][int(rnd()**2*min(n-1,38))]
    left,idx,pos = location[node]
    right,jdx,slot = location[other]
    source = routes[left]
    target = routes[right]
    part = source[idx]
    dest = target[jdx]
    mode = rnd()
    if mode<.21:
        if left==right and idx==jdx:
            if pos and slot:
                return
            group = substitute(substitute(part,pos,other),slot,node)
            return left,right,replace(source,idx,group),()
        source = replace(source,idx,substitute(part,pos,other))
        target = replace(source if left==right else target,jdx,substitute(dest,slot,node))
        return left,right,target if left==right else source,target
    if mode<.32:
        if left==right:
            start,stop = sorted((idx,jdx))
            if start==stop:
                return
            return left,right,source[:start]+source[start:stop+1][::-1]+source[stop+1:],()
        if rnd()<.5:
            return left,right,replace(source,idx,dest),replace(target,jdx,part)
        if rnd()<.5:
            return left,right,source[:idx]+target[jdx:],target[:jdx]+source[idx:]
        return left,right,source[:idx]+target[:jdx+1][::-1],source[idx:][::-1]+target[jdx+1:]
    if mode<.46:
        if left==right and idx==jdx:
            return
        source = source[:idx]+source[idx+1:]
        if left==right:
            target = source
            jdx -= idx<jdx
        insert = jdx+(rnd()<.5)
        target = target[:insert]+(part,)+target[insert:]
    else:
        dispatch = mode<.81
        if dispatch and (node>eligible or len(dest)>=5 or (left==right and idx==jdx)):
            return
        if not pos and len(part)>1:
            if rnd()<.65:
                return
            rest = part[1:]
        else:
            rest = part[:pos]+part[pos+1:]
        source = replace(source,idx,rest) if rest else source[:idx]+source[idx+1:]
        if left==right:
            target = source
            jdx -= not rest and idx<jdx
        if dispatch:
            target = replace(target,jdx,dest+(node,))
        else:
            insert = jdx+(rnd()<.5)
            target = target[:insert]+((node,),)+target[insert:]
    return left,right,target if left==right else source,target

def score(info,penalty,price):
    load,first,second,used = info
    over = max(0,load-capacity)
    value = first+penalty*over+price*used
    if second<first:
        value = min(value,second+penalty*max(0,load+equipment-capacity)+price*2)
    return value

def anneal(routes,steps,hot):
    routes = list(routes)
    location = [None]*(n+1)
    infos = list(map(evaluate,routes))
    def update(index):
        for position,group in enumerate(routes[index]):
            for slot,node in enumerate(group):
                location[node] = index,position,slot
    for index in range(len(routes)):
        update(index)
    price = rnd()*3+1
    penalty = 2.0
    for step in range(steps):
        if not step%1000:
            if now()>=end:
                return
            progress = step/steps
            temperature = hot*(.14/hot)**progress
            penalty = min(32,1.4+progress**4*35)
            count = sum(info[3]+(info[1]-info[2]>price and info[0]+equipment<=capacity) for info in infos)
            price = min(14,max(.1,price+.15*(count-inventory)))
            values = [score(info,penalty,price) for info in infos]
        move = change(routes,location)
        if not move:
            continue
        left,right,source,target = move
        if source==routes[left] and (left==right or target==routes[right]):
            continue
        first = evaluate(source)
        if not first:
            continue
        value = score(first,penalty,price)
        delta = value-values[left]
        if left!=right:
            second = evaluate(target)
            if not second:
                continue
            other = score(second,penalty,price)
            delta += other-values[right]
        if delta>0 and rnd()>math.exp(-delta/temperature):
            continue
        routes[left],infos[left],values[left] = source,first,value
        update(left)
        if left!=right:
            routes[right],infos[right],values[right] = target,second,other
            update(right)
        if progress>.18:
            record(source,first)
            if left!=right:
                record(target,second)
        if progress>.35 and (delta<0 or step%50==0):
            consider(routes)
    consider(routes)

def master():
    import gurobipy as gp
    from scipy.sparse import csc_matrix
    from scipy.optimize import linprog
    import warnings
    keys = list(pool)
    forced = {(tuple(sorted(node for group in route for node in group)),count) for route,count in best}
    if len(keys)>1950:
        indices = []
        values = []
        pointers = [0]
        for nodes,count in keys:
            indices.extend(nodes)
            indices.extend((0,n+1))
            values.extend([1]*len(nodes))
            values.extend((count,1))
            pointers.append(len(indices))
        matrix = csc_matrix((values,indices,pointers),shape=(n+2,len(keys)))
        costs = np.array([pool[key][0] for key in keys])
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            res = linprog(costs,A_ub=matrix[[0,n+1]],b_ub=[inventory,fleet],A_eq=matrix[1:n+1],b_eq=np.ones(n),method='highs-ds',options={'threads':2,'time_limit':min(6,max(.1,end-now()))})
        if not res.success:
            return
        ranking = res.lower.marginals + np.random.default_rng(rand(1000000)).random(len(keys))*choice([.1,1,3,6])
        order = ranking.argsort()
        if len(keys)>32000:
            keep = set(keys[index] for index in order[:16000]) | forced
            for key in keys:
                if key not in keep:
                    del pool[key]
        keys = list(forced | {keys[index] for index in order[:1920]})
    if now()>=end:
        return
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.Model(env=env) as model:
            model.Params.Threads = 2
            model.Params.TimeLimit = max(.1,min(4,end-now()))
            model.Params.MIPGap = 0
            model.Params.Seed = rand(100000)
            covering = [[] for _ in range(n+1)]
            variables = []
            for key in keys:
                variable = model.addVar(obj=pool[key][0],vtype='B')
                variable.Start = int(key in forced)
                variables.append(variable)
                for node in key[0]:
                    covering[node].append(variable)
            for node in customers:
                model.addConstr(gp.quicksum(covering[node])==1)
            model.addConstr(gp.quicksum(variables)<=fleet)
            model.addConstr(gp.quicksum(key[1]*variable for key,variable in zip(keys,variables))<=inventory)
            model.optimize()
            if model.SolCount:
                consider([pool[key][1] for key,variable in zip(keys,variables) if variable.X>.5])

for trial in range(10):
    seed = initial(2*math.pi*rnd())
    consider(seed)
    if now()>end:
        break
iteration = 0
while now()<end:
    if iteration%5==0:
        seed = initial(2*math.pi*rnd())
        hot = 6
    else:
        seed = [route for route,count in best]
        hot = choice([1.7,2.5,3.5,4.5,5])
    anneal(seed,choice([110000,180000,260000]),hot)
    iteration += 1
    if now()<end-1 and (iteration%3==0 or len(pool)>32000):
        master()
print('finished',best_cost,iteration,flush=True)
