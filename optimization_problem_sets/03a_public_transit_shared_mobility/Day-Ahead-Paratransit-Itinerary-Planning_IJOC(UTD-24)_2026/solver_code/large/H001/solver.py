import os, sys, time, json, io, base64
from pathlib import Path
start = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + budget - min(45, budget * .1)
for key in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key] = '1'
import numpy as np
import scipy.sparse as sp
import gurobipy as gp

source, output = map(Path, sys.argv[1:])
config = json.loads(source.read_text())
with np.load(source.parent / config['data_file'], allow_pickle=False) as data:
    globals().update(dict(data))
nr, ni, fleet = config['routes'], config['itineraries'], config['fleet']
cost = config['dispatch_cost'] + route_cost
prob = weights / weights.sum()
gain = config['dispatch_cost'] - link_cost
rows = np.arange(nr)
ids = np.arange(ni)
assert np.array_equal(r_base[:nr], rows) and np.array_equal(i_base[:nr], rows)
base_start = np.searchsorted(i_base, ids)
active = np.logical_or.reduceat(live[:,r_base], base_start, axis=1)
eligible = in_open & live[:,in_r] & active[:,in_i]
links = arc_open & live[:,arc_from] & live[:,arc_to]
env = gp.Env(empty=True)
env.setParam('OutputFlag',0)
env.setParam('Threads',2)
env.start()
cover = sp.csc_matrix((np.ones(len(i_base)),(r_base,i_base)),shape=(nr,ni))
master = gp.Model(env=env)
choose = master.addMVar(ni,vtype='B')
master.addMConstr(cover,choose,'=',np.ones(nr))
master.addConstr(choose.sum() <= fleet)
master.Params.MIPGap = 1e-7
master.Params.TimeLimit = 2

def select(values):
    choose.Obj = values
    master.optimize()
    result = choose.X > .5
    assert result.sum() <= fleet and np.all(cover @ result == 1)
    return result

def ownership(selected):
    owner = np.empty(nr,dtype=int)
    mask = selected[i_base]
    owner[r_base[mask]] = np.flatnonzero(mask)
    return owner

def scenario(index, selected, owner, optimize):
    special = ns[index]
    regular = live[index] & ~special
    credit = removal_credit[index,owner].astype(float)
    parent = i_base[owner]
    node = np.where(special,ni+rows,parent)
    pair = np.flatnonzero(eligible[index] & selected[in_i])
    benefit = np.where(special,cost,credit)
    pair = pair[(benefit[in_r[pair]] > insertion_cost[index,pair]) & (node[in_r[pair]] != in_i[pair])]
    edge = np.flatnonzero(links[index] & (gain[index]>0) & (node[arc_from]!=node[arc_to]))
    def potential(end):
        best = np.zeros(nr)
        np.maximum.at(best,end[edge],gain[index,edge])
        return best
    useful = special | (regular & (credit-cost+potential(arc_from)+potential(arc_to)>0))
    edge = edge[useful[arc_from[edge]] & useful[arc_to[edge]]]
    direct = np.flatnonzero(useful & regular)
    count = len(direct)+len(pair)+len(edge)
    values = np.r_[credit[direct]-cost[direct],benefit[in_r[pair]]-insertion_cost[index,pair],gain[index,edge]]
    capacity = ni+nr
    columns = np.arange(count)
    directcol,paircol,edgecol = np.split(columns,[len(direct),len(direct)+len(pair)])
    rowids = [parent[direct],in_i[pair],node[in_r[pair]]]
    colids = [directcol,paircol,paircol]
    coeff = [np.ones(len(col)) for col in colids]
    for offset,end in enumerate([arc_from,arc_to]):
        shift = capacity+offset*nr
        specpair = special[in_r[pair]]
        rowids.extend([shift+end[edge],shift+direct,shift+in_r[pair[specpair]]])
        colids.extend([edgecol,directcol,paircol[specpair]])
        coeff.extend([np.ones(len(edge)),-np.ones(len(direct)),np.ones(specpair.sum())])
    rhs = np.r_[np.ones(capacity),special,special]
    matrix = sp.csr_matrix((np.concatenate(coeff),(np.concatenate(rowids),np.concatenate(colids))),shape=(len(rhs),count))
    keep = np.asarray((matrix>0).sum(axis=1)).ravel()>rhs
    used = np.zeros(count,bool)
    if optimize and time.monotonic()<deadline-2:
        with gp.Model(env=env) as model:
            model.Params.Threads = 1
            model.Params.MIPGap = 1e-8
            model.Params.TimeLimit = min(2.,deadline-time.monotonic())
            variables = model.addMVar(count,vtype='B',obj=-values)
            model.addMConstr(matrix[keep],variables,'<',rhs[keep])
            model.optimize()
            if model.SolCount:
                used = variables.X>.5
    assert np.all(matrix @ used <= rhs)
    outbound = special.copy()
    use = np.zeros(len(i_base),bool)
    insert = np.zeros(len(in_i),bool)
    balance = np.zeros_like(use)
    arc = np.zeros(len(arc_from),bool)
    use[owner[direct[used[directcol]]]] = True
    insert[pair[used[paircol]]] = True
    targets = in_r[insert]
    outbound[targets] = False
    balance[owner[targets[~special[targets]]]] = True
    arc[edge[used[edgecol]]] = True
    pool = np.zeros(nr,bool)
    pool[in_r[eligible[index]]] = True
    ymask = regular[r_base]
    bmask = ymask & pool[r_base]
    assert not np.any(balance & ~bmask)
    deliveries = np.bincount(in_r[insert],minlength=nr)
    assert np.array_equal(deliveries+outbound,special.astype(int)+np.bincount(r_base[balance],minlength=nr))
    occupied = np.bincount(i_base[use|balance],minlength=ni)+np.bincount(in_i[insert],minlength=ni)
    assert np.all(occupied <= selected) and not np.any(use & balance)
    served = outbound | use[owner]
    for ends in (arc_from,arc_to):
        assert np.all(np.bincount(ends[arc],minlength=nr) <= served)
    actual = cost[outbound].sum() + cost[r_base[use]].sum() - removal_credit[index,use|balance].sum() + insertion_cost[index,insert].sum() - gain[index,arc].sum()
    assert abs(actual - cost[special].sum() + values@used)<1e-6
    return np.concatenate([outbound[special],use[ymask],insert[eligible[index]],balance[bmask],arc[links[index]]]),actual

best_value = float('inf')
def export(selected):
    global best_value
    owner = ownership(selected)
    parts = [selected]
    total = staff_cost[selected].sum()
    for index,weight in enumerate(prob):
        block,value = scenario(index,selected,owner,True)
        parts.append(block)
        total += weight*value
    print('exact evaluation',round(total,5),'time',round(time.monotonic()-start,2),flush=True)
    if total < best_value:
        stream = io.BytesIO()
        np.savez_compressed(stream,decisions=np.concatenate(parts).astype(np.float64))
        temp = output.with_suffix('.tmp')
        temp.write_text(json.dumps(dict(objective=float(total),npz_base64=base64.b64encode(stream.getvalue()).decode())))
        temp.replace(output)
        best_value = total

def top_two(size, destinations, offers):
    top = np.zeros(size,np.float32)
    np.maximum.at(top,destinations,offers)
    hit = (offers==top[destinations]) & (offers>0)
    second = np.zeros_like(top)
    np.maximum.at(second,destinations,np.where(hit,0,offers))
    repeats = np.bincount(destinations[hit],minlength=size)>1
    second[repeats] = top[repeats]
    return top,np.where(hit,second[destinations],top[destinations])

def estimate(selected, steps=24, scoring=False):
    owner = ownership(selected)
    parent = i_base[owner]
    compact = selected.cumsum()-1
    width = selected.sum()+nr
    length = width*len(prob)
    offset = np.arange(len(prob))[:,None]*width
    node = (offset+np.where(ns,selected.sum()+rows,compact[parent])).ravel()
    credit = removal_credit[:,owner].astype(np.float32)
    reward = np.where(ns,cost,credit).astype(np.float32)
    single = np.where(live,reward-cost,-100).astype(np.float32).ravel()
    scenario_id,position = np.where(eligible & selected[in_i])
    src = scenario_id*width+compact[in_i[position]]
    target = scenario_id*nr+in_r[position]
    dst = node[target]
    profit = reward.ravel()[target]-insertion_cost[scenario_id,position]
    profit[src==dst] = -100
    arc_id,arc_pos = np.where(links & (gain>0))
    tail = arc_id*nr+arc_from[arc_pos]
    head = arc_id*nr+arc_to[arc_pos]
    saving = gain[arc_id,arc_pos].astype(np.float32)
    saving[node[tail]==node[head]] = -100
    if scoring:
        valid = profit>0
        scenario_id,src,dst,profit = (array[valid] for array in (scenario_id,src,dst,profit))
        possible = single.copy()
        for ends in (tail,head):
            largest = np.zeros_like(single)
            np.maximum.at(largest,ends,saving)
            possible += largest
        valid = (saving>0) & (possible[tail]>0) & (possible[head]>0)
        arc_id,tail,head,saving = (array[valid] for array in (arc_id,tail,head,saving))
    ports = np.r_[tail,head+single.size]
    endpoints = np.r_[node,src,dst]
    source_price = np.full_like(profit,6.)
    dest_price = source_price.copy()
    tail_price = np.full_like(saving,5.)
    head_price = tail_price.copy()
    for step in range(steps):
        port,other = top_two(2*single.size,ports,np.r_[saving-head_price,saving-tail_price])
        outgoing,incoming = np.split(port,2)
        direct = single+incoming+outgoing
        top,cavity = top_two(length,endpoints,np.r_[direct,profit-dest_price,profit-source_price])
        alternative,src_new,dst_new = np.split(cavity,[single.size,single.size+len(src)])
        tail_new = np.maximum(other[:len(tail)],(alternative-single-incoming)[tail])
        head_new = np.maximum(other[len(tail):],(alternative-single-outgoing)[head])
        for old,new in ((source_price,src_new),(dest_price,dst_new),(tail_price,tail_new),(head_price,head_new)):
            old += .64*(new-old)
    net = top.reshape(-1,width).sum(1).astype(float)
    for index,excess in [(scenario_id,profit-source_price-dest_price),(arc_id,saving-tail_price-head_price)]:
        net -= np.bincount(index,np.maximum(0,excess),minlength=len(prob))
    score = staff_cost[selected].sum()+prob@(ns@cost-net)
    if scoring:
        return score,None
    received = np.full(single.size,-100,np.float32)
    np.maximum.at(received,target,-insertion_cost[scenario_id,position]-source_price)
    direct_offer = (incoming+outgoing).reshape(live.shape)-cost.astype(np.float32)
    adjustment = np.where(live & ~ns,np.maximum(direct_offer,received.reshape(live.shape)),-100)
    route_value = np.maximum.reduceat(adjustment[:,r_base]+removal_credit,base_start,axis=1)
    target_value = reward-top[node].reshape(live.shape)
    offer = target_value[:,in_r]-insertion_cost
    offer[scenario_id,position] = profit-dest_price
    offer[~eligible] = -100
    insert_value = offer.reshape(len(prob),ni,3).max(2)
    values = staff_cost - prob @ np.maximum(0,np.maximum(route_value,insert_value))
    return score,values

rng = np.random.default_rng(912)
current = select(staff_cost)
best_estimate = np.inf
seen = set()
pool = []
averaged = None
for iteration in range(18):
    if time.monotonic()>deadline-23:
        break
    score,values = estimate(current)
    print('cover',iteration,round(score,4),round(time.monotonic()-start,2),flush=True)
    pool.append((score,iteration,current))
    seen.add(current.tobytes())
    if score < best_estimate:
        best_estimate = score
        best_cover = current
    averaged = values if averaged is None else .6*values+.4*averaged
    for trial in range(6):
        noise = rng.normal(size=ni) * (.045*trial + (.09 if iteration>9 else 0))
        current = select(averaged+noise)
        if current.tobytes() not in seen:
            break
if not pool:
    export(current)
    sys.exit(0)
export(best_cover)
checked = {best_cover.tobytes()}
search_end = min(deadline-105,start+max(55,budget*.36))

def consider(candidate):
    global best_cover,best_estimate,averaged
    key = candidate.tobytes()
    if key in seen or time.monotonic() >= search_end:
        return
    seen.add(key)
    assert candidate.sum() <= fleet and np.all(cover @ candidate == 1)
    score,values = estimate(candidate,24,True)
    pool.append((score,len(pool),candidate))
    if score < best_estimate:
        best_estimate,best_cover = score,candidate
        if len(pool)%3 == 0:
            averaged = .65*estimate(candidate)[1]+.35*averaged
        print('improved estimate',score,len(pool),flush=True)

def exchanges(first,second):
    left = i_base[ownership(first)]
    right = i_base[ownership(second)]
    changed = left != right
    graph = sp.csr_matrix((np.ones(changed.sum()),(left[changed],right[changed])),shape=(ni,ni))
    _,labels = sp.csgraph.connected_components(graph,directed=False)
    groups = np.unique(labels[left[changed]])
    if len(groups)<2:
        return
    changes = [np.flatnonzero(labels==group) for group in groups]
    delta = np.array([len(group)-2*int(first[group].sum()) for group in changes])
    for index,group in enumerate(changes):
        if delta[index]==0:
            candidate = first.copy()
            candidate[group] = second[group]
            yield candidate
        elif delta[index]>0:
            for other in np.flatnonzero(delta==-delta[index]):
                candidate = first.copy()
                swap = np.r_[group,changes[other]]
                candidate[swap] = second[swap]
                yield candidate

for epoch in range(6):
    if time.monotonic() >= search_end:
        break
    reference = best_cover
    for _,_,alternate in sorted(pool)[:24]:
        for candidate in exchanges(reference,alternate):
            consider(candidate)
        if time.monotonic() >= search_end:
            break
    if time.monotonic() >= search_end:
        break
    _,prices = estimate(best_cover,32)
    master.Params.PoolSearchMode = 2
    master.Params.PoolSolutions = 45
    master.Params.TimeLimit = max(.1,min(18.,search_end-time.monotonic()))
    choose.Obj = .55*prices+.45*averaged+rng.normal(size=ni)*(.024*epoch)
    master.optimize()
    for number in range(master.SolCount):
        master.Params.SolutionNumber = number
        consider(choose.Xn>.5)
    print('epoch',epoch,len(pool),best_estimate,flush=True)

search_end = min(deadline-95,start+850)
members = np.split(r_base,base_start[1:])

def neighborhood(reference,prices):
    parent = i_base[ownership(reference)]
    moves = {}
    for itinerary in range(nr,ni):
        removed = np.unique(parent[members[itinerary]])
        affected = np.concatenate([members[index] for index in removed])
        added = affected if reference[itinerary] else np.r_[itinerary,np.setdiff1d(affected,members[itinerary])]
        delta = len(added)-len(removed)
        change = prices[added].sum()-prices[removed].sum()
        moves.setdefault(delta,[]).append((change,itinerary,removed,added,frozenset(affected)))
    ranked = []
    for delta,group in moves.items():
        if delta == 0:
            ranked.extend((move[0],(move,)) for move in group)
        if delta < 0:
            partners = sorted(moves.get(-delta,[]))[:42]
            for move in sorted(group)[:42]:
                for partner in partners:
                    if move[4].isdisjoint(partner[4]):
                        ranked.append((move[0]+partner[0],(move,partner)))
    for _,bundle in sorted(ranked,key=lambda item:item[0]):
        trial = reference.copy()
        for _,_,removed,added,_ in bundle:
            trial[removed] = False
            trial[added] = True
        if trial.tobytes() not in seen:
            yield trial

master.Params.PoolSearchMode = 0
master.Params.TimeLimit = 2
def combine(reference, baseline, batch):
    changes = [(score-baseline,trial ^ reference) for score,_,trial in batch if score < baseline]
    if len(changes)<2:
        return
    for attempt in range(5):
        merged = np.zeros(ni,bool)
        order = sorted(changes,key=lambda entry:entry[0]+attempt*.012*rng.normal())
        for _,change in order:
            if not np.any(merged & change):
                merged |= change
        candidate = reference ^ merged
        if candidate.sum()<=fleet:
            consider(candidate)

for cycle in range(12):
    if time.monotonic() >= search_end:
        break
    reference = best_cover
    baseline,first_entry = best_estimate,len(pool)
    _,prices = estimate(reference,32)
    prices = .65*prices+.35*averaged
    for number,candidate in enumerate(neighborhood(reference,prices)):
        if number >= 34 or time.monotonic() >= search_end:
            break
        consider(candidate)
    if time.monotonic() >= search_end:
        break
    combine(reference,baseline,pool[first_entry:])
    examples = sorted(pool)[:550]
    changes = np.stack([entry[2] for entry in examples]).astype(float)-best_cover
    errors = np.array([entry[0]-best_estimate for entry in examples])-changes@prices
    kernel = changes@changes.T
    kernel.flat[::len(examples)+1] += .65
    corrected = prices + changes.T@np.linalg.solve(kernel,errors)
    reference,baseline,first_entry = best_cover,best_estimate,len(pool)
    for number in range(20):
        if time.monotonic() >= search_end:
            break
        candidate = select(corrected+rng.normal(size=ni)*(.014*number))
        consider(candidate)
    combine(reference,baseline,pool[first_entry:])
    print('local search',cycle,len(pool),best_estimate,flush=True)

finalists = sorted(pool)[:16]
refined = []
for score,iteration,candidate in finalists:
    if time.monotonic()>deadline-70:
        break
    refined.append((estimate(candidate,48,True)[0],iteration,candidate))
for score,iteration,candidate in sorted(refined)+finalists:
    if len(checked)>=9 or time.monotonic()>deadline-18:
        break
    if candidate.tobytes() in checked:
        continue
    checked.add(candidate.tobytes())
    export(candidate)
