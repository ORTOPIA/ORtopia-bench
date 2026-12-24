import os, sys, time, json, base64, io, itertools
from pathlib import Path
start = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + max(1, budget - 40)
for var in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[var] = '1'
import numpy as np

source = Path(sys.argv[1])
output = Path(sys.argv[2])
config = json.loads(source.read_text())
limits = config['assortment']['resource_limits']
cap = np.array([limits['sku_count'],limits['shelf_units'],*limits['overlapping_quotas']])
with np.load(source.parent/config['data_file'], allow_pickle=False) as data:
    items, resource, delta, returns, den, pairs = (data[key] for key in ('items','resource','delta','returns','den','pairs'))
size = len(items)
left,right = pairs.T
best = -1

def evaluate(total):
    mass = total[1:4]/delta
    rows = []
    for value in mass:
        choices = []
        if value <= 2:
            for first in (max(0.,value-1),min(1.,value)):
                choices.append([first,0.,value-first])
        if value >= 1:
            for second in (max(0.,value-2),min(1.,value-1)):
                choices.append([1.,second,value-1-second])
        rows.append(choices)
    levels = np.clip(np.array(list(itertools.product(*rows))),0,1)
    scores = (total[0]+(returns*levels*total[None,4:,None]).sum((1,2)))/(1+(den*levels).sum((1,2)))
    index = scores.argmax()
    return scores[index],levels[index]

def save(mask):
    global best, incumbent, best_total, best_levels
    total = items[mask].sum(axis=0)
    score, levels = evaluate(total)
    if score > best:
        used = resource[mask].sum(axis=0)
        assert np.all(used<=cap) and not (mask[left]&mask[right]).any()
        flags = np.zeros((3,3),dtype=np.int8)
        flags[:,0] = levels[:,1]>0
        assert np.all(flags[:,:2]<=levels[:,:2])
        assert np.max(abs(levels.sum(1)-total[1:4]/delta))<1e-9
        stream = io.BytesIO()
        np.savez_compressed(stream,selected=np.packbits(mask,bitorder='big'),z=levels,y=flags,objective=np.float64(score))
        temp = Path(str(output)+'.tmp')
        temp.write_text(json.dumps({'npz_base64':base64.b64encode(stream.getvalue()).decode()}))
        temp.replace(output)
        best,incumbent,best_total,best_levels = score,mask.copy(),total,levels
        print(round(time.monotonic()-start,2),score,used,levels.round(5).tolist(),flush=True)
    return score,levels,total

save(np.zeros(size,bool))
ends = np.concatenate((left,right))
order = np.argsort(ends,kind='stable').astype(np.int32)
degree = np.bincount(ends,minlength=size)
assert degree.max()<=4
slots = np.arange(4*size,dtype=np.int32).reshape(size,4)
valid = slots[np.arange(4)<degree[:,None]]
position = np.empty(len(order),np.int32)
position[order] = valid
reverse = np.full(4*size,4*size,np.int32)
reverse[position[:len(left)]] = position[len(left):]
reverse[position[len(left):]] = position[:len(left)]
reverse = reverse.reshape(size,4)
adj = reverse//4
del ends,order,position,valid,slots
features = items.astype(np.float32)

def round_set(priority,weights):
    priorities = np.r_[priority,-np.inf].astype(np.float32)
    priorities[:size][weights<=0] = -np.inf
    chosen = np.zeros(size+1,bool)
    active = np.flatnonzero(weights>0)
    while active.size:
        neighbors = adj[active]
        local = priorities[active]>=priorities[neighbors].max(1)
        winners = active[local]
        chosen[winners] = True
        chosen[size] = False
        collisions = chosen[left]&chosen[right]
        if collisions.any():
            chosen[right[collisions]] = False
            winners = winners[chosen[winners]]
        priorities[winners] = -np.inf
        priorities[adj[winners]] = -np.inf
        active = active[np.isfinite(priorities[active])]
    mask = chosen[:size]
    for col in range(5):
        excess = resource[mask,col].sum()-cap[col]
        if excess>0:
            ids = np.flatnonzero(mask & (resource[:,col]>0))
            ids = ids[np.argsort(weights[ids]/resource[ids,col])]
            mask[ids[:1+np.searchsorted(resource[ids,col].cumsum(),excess)]] = False
    return mask

def gradient(total,levels,score,segments):
    slope = (returns*total[4:,None]-score*den)/delta[:,None]
    return np.r_[1.,slope[np.arange(3),segments],(levels*returns).sum(1)].astype(np.float32)

def beliefs(weights,steps,initial=None):
    messages = np.zeros((size,4),np.float32)
    field = np.zeros(size,np.float32) if initial is None else (initial.astype(np.float32)-.5)*.08
    buffer = np.zeros(4*size+1,np.float32)
    for step in range(steps):
        if time.monotonic()>deadline: break
        net = weights+field-((messages[:,0]+messages[:,1])+(messages[:,2]+messages[:,3]))
        np.add(messages,net[:,None],out=buffer[:-1].reshape(size,4))
        np.maximum(buffer,0,out=buffer)
        messages *= .48
        messages += .52*buffer[reverse]
        if step>=steps//3:
            field *= .95
            field += (.003+.013*(step/steps)**3)*np.clip(net,-.15,.15)
        elif initial is not None:
            field *= .93
    return net if 'net' in locals() else weights

from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components, maximum_flow, breadth_first_order

def crossover(parent, other, weights):
    outgoing = np.flatnonzero(parent & ~other)
    incoming = np.flatnonzero(other & ~parent)
    split = len(outgoing)
    vertices = np.concatenate((outgoing,incoming))
    count = len(vertices)
    if not count:
        return parent.copy()
    lookup = np.full(size+1,-1,np.int32)
    lookup[incoming] = np.arange(split,count)
    targets = lookup[adj[outgoing]]
    rows,cols = np.nonzero(targets>=0)
    source_id, sink_id = count,count+1
    src = np.r_[np.full(split,source_id),np.arange(split,count),rows]
    dst = np.r_[np.arange(split),np.full(len(incoming),sink_id),targets[rows,cols]]
    capacity = np.rint(np.maximum(weights[vertices],0)*1000000).astype(np.int64)
    capacities = np.r_[capacity,np.full(len(rows),capacity.max()+1)]
    graph = coo_matrix((capacities,(src,dst)),shape=(count+2,count+2)).tocsr()
    flow = maximum_flow(graph,source_id,sink_id).flow
    residual = graph-flow
    residual.eliminate_zeros()
    reachable = np.zeros(count+2,bool)
    reachable[breadth_first_order(residual,source_id,directed=True,return_predecessors=False)] = True
    result = parent.copy()
    result[outgoing] = reachable[:split]
    result[incoming] = ~reachable[split:count]
    return result

def combine(parent,other,weights,balance=False):
    changed = np.flatnonzero(parent!=other)
    if not changed.size:
        return parent.copy()
    lookup = np.full(size+1,-1,np.int32)
    lookup[changed] = np.arange(len(changed))
    targets = lookup[adj[changed]]
    sources,cols = np.nonzero(targets>=0)
    graph = coo_matrix((np.ones(len(cols),np.int8),(sources,targets[sources,cols])),shape=(len(changed),)*2)
    count,labels = connected_components(graph,directed=False)
    sign = np.where(other[changed],1.,-1.)
    gains = np.bincount(labels,weights[changed]*sign)
    if balance and count>2:
        from scipy.optimize import linprog
        shifts = np.array([np.bincount(labels,items[changed,col]*sign) for col in (2,3)])
        residual = delta[1:]-items[parent,2:4].sum(0)
        costs = np.r_[-gains,1.5,1.5,1.5,1.5]
        equality = np.column_stack((shifts,np.eye(2),-np.eye(2)))
        solution = linprog(costs,A_eq=equality,b_eq=residual,bounds=[(0,1)]*count+[(0,None)]*4,method='highs-ds',options={'time_limit':2.})
        if solution.success:
            gains = solution.x[:count]-.5
    result = parent.copy()
    result[changed] ^= gains[labels]>0
    return result

def polish(mask,weights):
    padded = np.r_[mask,False]
    values = np.r_[weights,0.]
    for iteration in range(15):
        if time.monotonic()>deadline: break
        occupied = values*padded
        if not iteration:
            candidates = np.flatnonzero((~mask)&(weights>0))
        gains = values[candidates]-occupied[adj[candidates]].sum(1)
        ids = candidates[gains>1e-6]
        if not len(ids): break
        rank = np.zeros(size+1,np.float64)
        rank[ids] = gains[gains>1e-6]+ids*1e-14
        ids = ids[rank[ids]>rank[adj[ids]].max(1)]
        removed = adj[ids]
        removed = removed[padded[removed]]
        padded[removed] = False
        padded[ids] = True
        candidates = np.unique(adj[removed])
        candidates = candidates[(~padded[candidates])&(values[candidates]>0)]
    return padded[:size].copy()

def search():
    slopes = np.array([-.831,-.98,-.86])
    revenue = returns[:,2].copy()
    response = np.array([[26000.,16000.],[16000.,26000.]])
    previous = None
    pool = []
    price = 0.
    rng = np.random.default_rng(473)
    for iteration in range(112):
        if time.monotonic()>deadline: break
        coeff = np.r_[1.,slopes,revenue].astype(np.float32)
        weights = features@coeff-price*np.asarray(resource[:,1],np.float32)
        steps = [35,42,50,60,75,90][min(iteration,5)]
        noise = 0. if iteration<7 else rng.choice([0.,.002,.005,.012,.025])
        trial = weights+noise*rng.standard_normal(size,dtype=np.float32)
        if iteration>=10:
            steps = int(rng.choice([90,125,175,225]))
        priority = beliefs(trial,steps)
        if time.monotonic()>deadline and pool:
            break
        mask = round_set(priority,weights)
        raw = mask.copy()
        if iteration>=4:
            mask = crossover(pool[-1],mask,weights)
            mask = crossover(mask,incumbent,weights)
            mask = crossover(mask,pool[rng.integers(len(pool))],weights)
        else:
            for parent in pool[-4:]:
                mask = combine(mask,parent,weights)
        mask = polish(mask,weights)
        pool.append(mask)
        used = resource[mask].sum(0)
        if np.all(used<=cap):
            score,actual,total = save(mask)
        else:
            total = items[mask].sum(0)
            score,actual = evaluate(total)
        error = total[2:4]-delta[1:]
        print('tune',iteration,round(score,4),slopes, error, used[1],flush=True)
        if iteration>=5 and time.monotonic()<deadline:
            for alternate in (raw,pool[1],pool[4],incumbent):
                if time.monotonic()>deadline: break
                candidate = combine(mask,alternate,weights,True)
                if np.all(resource[candidate].sum(0)<=cap):
                    save(candidate)
        if previous is not None:
            change = slopes[1:]-previous[0]
            if np.linalg.norm(change)>.0002:
                update = np.outer(error-previous[1]-response@change,change)/(change@change)
                proposal = response+.7*update
                if np.linalg.eigvalsh((proposal+proposal.T)*.5).min()>1500:
                    response = proposal
        previous = slopes[1:].copy(),error.copy()
        slopes[1:] -= np.clip(np.linalg.solve(response,error),-.125,.125)*(.8 if iteration<10 else .45)
        bounds = (returns*total[4:,None]-score*den)/delta[:,None]
        slopes[1:] = np.clip(slopes[1:],bounds[1:,0],bounds[1:,2])
        slopes[0] = bounds[0,2] if total[1]<delta[0] else bounds[0,0]
        revenue = (returns*actual).sum(1)
        price = max(0.,price+float(used[1]-cap[1])/1500000)
    return pool

pool = search()
print('Final',best,flush=True)

