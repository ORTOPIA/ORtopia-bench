import os, sys, time, json, io, base64
from pathlib import Path

start = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + max(0, seconds - min(45, max(2, seconds*.06)))
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
import gurobipy as gp

source, output = map(Path, sys.argv[1:])
spec = json.loads(source.read_text())
data = np.load(source.parent/spec['data_file'], allow_pickle=False)
edges, travel, zones, pairs, weights, costs, fees = (data[key] for key in
    ('edges','time','zones','od','weight','edge_cost','node_cost'))
base = spec['base_edges']
count = len(costs)
vertices = spec['nodes']
origins, targets = pairs.T
tails, heads = edges[base:].T
budget, allowance = spec['edge_budget'], spec['node_budget']
slow, fast = spec['beta']
offset = 1+(fast-slow)*spec['breakpoint']
lookup = np.full((vertices,vertices), -1, int)
lookup[tuple(edges.T)] = np.arange(len(edges))
incoming = [np.flatnonzero(heads==node) for node in zones]
incident = [np.flatnonzero((heads==node)|(tails==node)) for node in zones]
destfee = np.zeros(vertices)
destfee[zones] = fees
coords = np.array(divmod(np.arange(vertices),spec['side'])).T
centers = (coords[heads]+coords[tails])/2
rng = np.random.default_rng(1948)
rows = np.arange(len(pairs))

def utility(distance):
    return np.minimum(1-slow*distance,offset-fast*distance)

def junctions(selected):
    used = np.bincount(heads[selected], minlength=vertices)>0
    incomplete = np.bincount(np.concatenate((heads[~selected],tails[~selected])), minlength=vertices)>0
    return (used & incomplete)[zones]

def shortest(selected, paths=False):
    active = np.r_[np.ones(base,bool),selected]
    graph = csr_matrix((travel[active],tuple(edges[active].T)),shape=(vertices,vertices))
    return dijkstra(graph,return_predecessors=paths)

def export(selected):
    nodes = junctions(selected)
    assert selected@costs <= budget and nodes@fees <= allowance
    distances, pred = shortest(selected,True)
    flow = np.zeros((len(pairs),len(edges)))
    current = targets.copy()
    while np.any(current!=origins):
        active = rows[current!=origins]
        previous = pred[origins[active],current[active]]
        indices = lookup[previous,current[active]]
        assert np.all(indices>=0)
        flow[active,indices] = 1
        current[active] = previous
    assert np.all(flow[:,base:]<=selected)
    balance = np.zeros((len(pairs),vertices))
    routes, arcs = np.nonzero(flow)
    np.add.at(balance,(routes,edges[arcs,0]),1)
    np.add.at(balance,(routes,edges[arcs,1]),-1)
    balance[rows,origins] -= 1
    balance[rows,targets] += 1
    assert not balance.any()
    assessment = flow@travel
    assert np.allclose(assessment,distances[origins,targets])
    value = utility(assessment)
    assert value.min()>=0
    score = float(weights@value)
    buffer = io.BytesIO()
    np.savez_compressed(buffer,links=selected.astype(np.int64),intersections=nodes.astype(np.int64),value=value,flow=flow)
    temp = output.with_suffix('.tmp')
    temp.write_text(json.dumps(dict(objective=score,npz_base64=base64.b64encode(buffer.getvalue()).decode())))
    temp.replace(output)
    print(round(time.monotonic()-start,2),score,selected.sum(),selected@costs,nodes.sum(),nodes@fees,flush=True)
    return score

def gains(dist, options):
    old = dist[origins,targets]
    via = dist[origins[:,None],tails[options]]+travel[base+options]+dist[heads[options],targets[:,None]]
    return weights@np.maximum(utility(via)-utility(old)[:,None],0)

def greedy():
    selected = np.zeros(count,bool)
    dist = shortest(selected)
    while time.monotonic()<deadline:
        options = np.flatnonzero(~selected & (costs<=budget-costs@selected))
        if not len(options): break
        nodes = junctions(selected)
        extra = destfee.copy()
        extra[zones[nodes]] = 0
        price = costs[options]+2.1*extra[heads[options]]
        merit = gains(dist,options)/price**.83
        for edge in options[np.argsort(-merit)]:
            selected[edge] = True
            if fees@junctions(selected)<=allowance: break
            selected[edge] = False
        else: break
        dist = np.minimum(dist,dist[:,tails[edge],None]+travel[base+edge]+dist[heads[edge]])
    return selected

def sample(pool, selected, bits):
    dist,pred = shortest(selected,True)
    reward = weights*utility(dist[origins,targets])
    masks = np.zeros(len(pairs),np.int64)
    current = targets.copy()
    active = rows[current!=origins]
    while len(active):
        previous = pred[origins[active],current[active]]
        masks[active] |= bits[previous,current[active]]
        current[active] = previous
        active = rows[current!=origins]
    for choices,mask,score in zip(pool,masks.tolist(),reward.tolist()):
        if score>choices.get(mask,-1): choices[mask]=score

def summarize(pool):
    terms = {}
    for choices in pool:
        prior = []
        last = None
        for mask,score in sorted(choices.items(),key=lambda item:-item[1]):
            if any(other&mask==other for other in prior): continue
            if prior and last-score>1e-10:
                key = tuple(sorted(prior))
                terms[key] = terms.get(key,0)+last-score
            if not mask: break
            prior.append(mask)
            last = score
    return terms

def improve(current, free, limit):
    fixed = current.copy()
    fixed[free] = False
    bits = np.zeros_like(lookup,dtype=np.int64)
    bits[tails[free],heads[free]] = 1<<np.arange(len(free),dtype=np.int64)
    pool = [{} for _ in pairs]
    sample(pool,fixed,bits)
    sample(pool,current,bits)
    trial = fixed.copy()
    for step in range(16):
        if time.monotonic()>=deadline: return current
        if step==0: trial[free] = True
        elif step%3==1: trial[free] = current[free] ^ (rng.random(len(free))<.22)
        else: trial[free] = rng.random(len(free))<rng.uniform(.25,.85)
        sample(pool,trial,bits)
    terms = summarize(pool)
    with gp.Model(env=env) as model:
        model.Params.Threads = 2
        model.Params.MIPGap = .00005
        model.Params.FeasibilityTol = 1e-8
        model.Params.IntFeasTol = 1e-8
        variables = model.addVars(len(free),vtype='B')
        varmap = {int(edge):variables[pos] for pos,edge in enumerate(free)}
        for edge,var in varmap.items(): var.Start = int(current[edge])
        model.addConstr(gp.quicksum(costs[edge]*var for edge,var in varmap.items())<=budget-costs@fixed)
        nodecost = gp.LinExpr()
        for idx,around in enumerate(incident):
            if not len(incoming[idx]): continue
            changing = [varmap[edge] for edge in around if edge in varmap]
            active = fixed[incoming[idx]].any()
            missing = any(not fixed[edge] and edge not in varmap for edge in around)
            if not changing:
                if active and missing: nodecost += float(fees[idx])
                continue
            entering = [varmap[edge] for edge in incoming[idx] if edge in varmap]
            if not active and not entering: continue
            node = model.addVar(ub=1)
            nodecost += fees[idx]*node
            if missing:
                if active: node.LB = 1
                else:
                    for var in entering: model.addConstr(node>=var)
            else:
                complete = model.addVar(ub=1)
                for var in changing: model.addConstr(complete<=var)
                if active: model.addConstr(node+complete>=1)
                else:
                    for var in entering: model.addConstr(node+complete>=var)
        model.addConstr(nodecost<=allowance)
        products = {1<<pos:variables[pos] for pos in range(len(free))}
        def product(mask):
            if mask not in products:
                part = mask & -mask
                rest = product(mask-part)
                aux = model.addVar(ub=1)
                model.addConstr(aux<=rest)
                model.addConstr(aux<=products[part])
                products[mask] = aux
            return products[mask]
        objective = gp.LinExpr()
        for key,coef in sorted(terms.items(),key=lambda item:-item[1]):
            if len(products)*2+len(terms)>1550 and len(products)>400: break
            if len(key)==1: gain = product(key[0])
            else:
                gain = model.addVar(ub=1)
                model.addConstr(gain<=gp.quicksum(product(mask) for mask in key))
            objective += coef*gain
        model.setObjective(objective,gp.GRB.MAXIMIZE)
        model.update()
        if max(model.NumVars,model.NumConstrs)>1990: return current
        model.Params.TimeLimit = max(.01,min(limit,deadline-time.monotonic()))
        model.optimize()
        if model.SolCount:
            for edge,var in varmap.items(): fixed[edge] = var.X>.5
            if costs@fixed<=budget and fees@junctions(fixed)<=allowance: return fixed
    return current

def exchange(selected, incumbent):
    winner = selected
    options = np.flatnonzero(~selected)
    best_score = incumbent
    for drop in np.r_[-1,np.flatnonzero(selected)]:
        if time.monotonic()>=deadline: break
        fixed = selected.copy()
        if drop>=0: fixed[drop] = False
        feasible = options[costs[options]<=budget-costs@fixed]
        if not len(feasible): continue
        used = np.bincount(heads[fixed],minlength=vertices)>0
        missing = np.bincount(np.r_[heads[~fixed],tails[~fixed]],minlength=vertices)
        charge = destfee*used*(missing>0)
        src, dst = tails[feasible], heads[feasible]
        total = charge.sum()-charge[dst]+destfee[dst]*(missing[dst]>1)-charge[src]*(missing[src]==1)
        feasible = feasible[total<=allowance+1e-10]
        if not len(feasible): continue
        distance = shortest(fixed)
        old = weights@utility(distance[origins,targets])
        improvements = gains(distance,feasible)
        pos = np.argmax(improvements)
        result = old+improvements[pos]
        if result>best_score+1e-9:
            fixed[feasible[pos]] = True
            if costs@fixed<=budget and fees@junctions(fixed)<=allowance:
                winner = fixed
                best_score = result
    return winner

best = greedy()
score = export(best)
env = gp.Env(empty=True)
env.setParam('OutputFlag',0)
env.start()
iteration = 0
checked_score = None
stale = 0
while time.monotonic()<deadline and stale<1600:
    size = int(rng.integers(21,42))
    center = rng.integers(count)
    distance = np.linalg.norm(centers-centers[center],axis=1)
    if iteration%3==0:
        distance = np.minimum(distance,np.linalg.norm(centers-centers[rng.integers(count)],axis=1))
    priority = distance+rng.random(count)*1.5
    if iteration%4==1 or iteration%5==0:
        options = np.flatnonzero(~best)
        merit = gains(shortest(best),options)/costs[options]
        chosen = options[np.argsort(-merit*rng.exponential(size=len(options)))[:size//3]]
        priority[chosen] = -1
        priority[rng.choice(np.flatnonzero(best),size//3,replace=False)] = -1
    free = np.argsort(priority)[:size]
    if iteration%65==12 and score!=checked_score:
        checked_score = score
        candidate = exchange(best,score)
    else:
        candidate = improve(best,free,1.5)
    iteration += 1
    stale += 1
    if not np.array_equal(candidate,best):
        result = weights@utility(shortest(candidate)[origins,targets])
        if result>score+1e-9:
            best = candidate
            score = export(best)
            stale = 0
print('Neighborhoods:',iteration,flush=True)
