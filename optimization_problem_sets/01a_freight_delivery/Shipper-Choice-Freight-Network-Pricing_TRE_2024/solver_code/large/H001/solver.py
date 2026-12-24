import os
import time
import sys
import json
import base64
import io
from pathlib import Path

started = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = started + max(0, seconds - 35)
for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
import gurobipy as gp

source, output = map(Path, sys.argv[1:])
info = json.loads(source.read_text())
data = np.load(source.parent / info['data_file'], allow_pickle=False)
length = info['stops']
ports = info['ports']
classes = info['classes']
routes = np.repeat(data['route'], classes, axis=0)
fleet = data['fleet'].astype(int)
capacity = data['capacity'].astype(int)
cycle = data['cycle'].ravel().astype(int)
fixed = data['fixed'].ravel().astype(int)
count = len(routes)
orig, dest = np.where(~np.eye(ports, dtype=bool))
markets = len(orig)
demand = data['demand'][orig,dest].astype(int)
outside = data['outside'][orig,dest].astype(int)
utility = data['operator'][orig,dest].astype(int)
best_outside = outside.max(axis=1)
delta = utility - best_outside
start, offset = np.indices((length, length-1)).reshape(2,-1)
end = (start + offset + 1) % length
legs = ((np.arange(length)[:,None] - start) % length <= offset).astype(float)
index = np.full((ports,ports), -1)
index[orig,dest] = np.arange(markets)
market = index[routes[:,start], routes[:,end]]
handling = data['handling'].reshape(count,length,length)[:,start,end].astype(int)
margin = delta[market] - handling
width = len(start)
best = -1


def save(config, amounts):
    global best
    ships = np.zeros(count, dtype=np.int64)
    frequency = np.zeros_like(ships)
    cargo = np.zeros_like(market, dtype=float)
    for (service, number, freq), row in zip(config, amounts):
        ships[service] = number
        frequency[service] = freq
        cargo[service] = row
    assert len(set(item[0] for item in config)) == len(config)
    assert np.all(ships.reshape(-1,classes).sum(axis=0) <= fleet)
    assert np.all(frequency*cycle <= info['operating_time']*ships)
    assert np.all(frequency <= info['frequency_cap'])
    assert np.all((cargo >= 0) & (cargo == np.rint(cargo)))
    assert np.all(cargo @ legs.T <= (frequency*capacity[np.arange(count)%classes])[:,None])
    shipped = np.bincount(market.ravel(),cargo.ravel(),minlength=markets)
    assert np.all(shipped <= demand)
    aggregate = np.bincount(market.ravel(),np.repeat(frequency,width),minlength=markets)
    price = np.maximum(0.,delta + aggregate)
    multiplier = -best_outside.astype(float)
    slack = price - aggregate - utility - multiplier
    assert np.all((slack >= 0) & (slack <= info['utility_big_m']) & (slack*shipped == 0))
    assert np.all(multiplier >= 0) and np.all(-outside-multiplier[:,None] <= info["utility_big_m"])
    external = np.zeros(outside.shape)
    external[np.arange(markets),outside.argmax(axis=1)] = demand-shipped
    value = int(demand@multiplier + np.sum(external*outside) + utility@shipped
                + np.sum(cargo*(frequency[:,None]-handling)) - frequency@fixed)
    if value <= best:
        return
    best = value
    archive = io.BytesIO()
    np.savez_compressed(archive,ships=ships,frequency=frequency,cargo=cargo.ravel(),
                        price=price,multiplier=multiplier,external=external)
    tmp = output.with_suffix('.writing')
    tmp.write_text(json.dumps(dict(objective=value,npz_base64=base64.b64encode(archive.getvalue()).decode())))
    tmp.replace(output)
    print(round(time.monotonic()-started,2),value,config,flush=True)


save([],[])
env = gp.Env(empty=True)
env.setParam('OutputFlag',0)
env.setParam('Threads',1)
env.start()
options = []
values = []
duals = []
leg_prices = []
groups = {}


def preprocess():
    for service in range(count):
        kind = service % classes
        with gp.Model(env=env) as model:
            model.Params.Presolve = 0
            model.Params.Method = 1
            model.ModelSense = -1
            amount = model.addMVar(width,ub=demand[market[service]])
            limits = model.addMConstr(legs,amount,'<',np.zeros(length))
            for number in range(1,int(fleet[kind])+1):
                freq = min(info['frequency_cap'],number*info['operating_time']//int(cycle[service]))
                amount.Obj = margin[service]+freq
                limits.RHS = np.full(length,capacity[kind]*freq)
                model.optimize()
                prices = limits.Pi
                premium = np.zeros(markets)
                premium[market[service]] = np.maximum(0,margin[service]+freq-prices@legs)
                groups.setdefault((kind,number),[]).append(len(options))
                options.append((service,number,freq))
                values.append(model.ObjVal-fixed[service]*freq)
                duals.append(premium*demand)
                leg_prices.append(prices)
                if freq == info['frequency_cap']:
                    break
        if time.monotonic() >= deadline:
            sys.exit()


preprocess()
values = np.array(values)
duals = np.array(duals)
leg_prices = np.array(leg_prices)
services, numbers, freqs = np.array(options).T
cache = {}


def allocate(ids, exact=False):
    ids = tuple(sorted(ids))
    if not exact and ids in cache:
        return cache[ids]
    selected = list(ids)
    active = services[selected]
    freq = freqs[selected]
    profit = margin[active]+freq[:,None]
    pairs = market[active]
    limit = np.repeat(freq*capacity[active%classes],length)
    cost = fixed[active]@freq
    prices = leg_prices[selected]
    keep = (profit>0) & (profit-prices@legs >= -1)
    while True:
        row, col = np.where(keep)
        moves = pairs[row,col]
        available = demand[moves]
        shared, inverse, totals = np.unique(moves,return_inverse=True,return_counts=True)
        split = np.flatnonzero(totals[inverse]>1)
        overlap = shared[totals>1]
        coupling = sparse.csc_matrix((np.ones(len(split)),(np.searchsorted(overlap,moves[split]),split)),shape=(len(overlap),len(row)))
        matrix = sparse.vstack([sparse.block_diag([legs[:,mask] for mask in keep],format='csc'),coupling],format='csc')
        rhs = np.r_[limit,demand[overlap]]
        rewards = profit[row,col].astype(float)
        result = linprog(-rewards,A_ub=matrix,b_ub=rhs,bounds=np.column_stack((np.zeros(len(row)),available)),method='highs-ds',options={'presolve':False})
        prices = -result.ineqlin.marginals[:len(limit)].reshape(-1,length)
        premium = np.zeros(markets)
        reduced = profit-prices@legs
        np.maximum.at(premium,moves,reduced[row,col])
        missing = (~keep) & (reduced > premium[pairs]+1e-6)
        if not missing.any():
            break
        keep |= missing
    bound = -result.fun-cost
    if not exact:
        cache[ids] = (bound,premium*demand)
        return cache[ids]
    cache[ids] = (bound,premium*demand)
    allocation = result.x
    if np.max(abs(allocation-np.rint(allocation)))>1e-6:
        integer = milp(-rewards,integrality=1,bounds=Bounds(0,available),constraints=LinearConstraint(matrix,-np.inf,rhs),options={'time_limit':max(.1,min(4.,deadline-time.monotonic())),'mip_rel_gap':0.0})
        allocation = integer.x if integer.x is not None else np.floor(allocation+1e-7)
    amounts = np.zeros_like(profit)
    amounts[row,col] = np.rint(allocation).astype(int)
    save([options[item] for item in ids],amounts)
    return bound,premium*demand


def rank(pool,premium):
    pool = np.asarray(pool,dtype=int)
    score = values[pool]-np.minimum(duals[pool],premium).sum(axis=1)
    order = np.argsort(-score)
    return list(zip(score[order],pool[order]))


def main_pairs():
    candidates = []
    primary = [np.concatenate([groups[kind,size] for size in range(9,int(fleet[kind])+1) if (kind,size) in groups]) for kind in range(2)]
    residual = [[0]+[max(values[groups[kind,size]]) for size in range(1,9)] for kind in range(2)]
    for first in primary[0]:
        other = primary[1]
        joint = values[first]+values[other]-np.minimum(duals[first],duals[other]).sum(axis=1)
        estimates = joint + .83*(residual[0][fleet[0]-numbers[first]]+np.array(residual[1])[fleet[1]-numbers[other]])
        for pos in np.argsort(-estimates)[:20]:
            candidates.append((estimates[pos],(first,other[pos])))
    return sorted(candidates,reverse=True)


def extensions(pair, breadth):
    bound,premium = allocate(pair)
    tails = []
    for kind,item in enumerate(pair):
        left = int(fleet[kind]-numbers[item])
        if not left:
            tails.append([(0,None)])
            continue
        tails.append(rank([idx for idx in groups[kind,left] if services[idx]!=services[item]],premium)[:breadth])
    candidates = []
    for gain,first in tails[0]:
        combined = premium if first is None else np.maximum(premium,duals[first])
        for extra,second in tails[1]:
            if second is not None:
                extra = values[second]-np.minimum(combined,duals[second]).sum()
            config = pair+tuple(idx for idx in (first,second) if idx is not None)
            candidates.append((bound+gain+extra,config))
    return sorted(candidates,reverse=True)


def run():
    pairs = main_pairs()
    shortlist = []
    for position,(_,pair) in enumerate(pairs[:350]):
        if time.monotonic() >= deadline:
            return
        choices = extensions(pair,12)
        shortlist.extend(choices[:12])
        if position < 8:
            allocate(choices[0][1],True)
    tested = set()
    for estimate,config in sorted(shortlist,reverse=True):
        if estimate < best+.999 or time.monotonic() >= deadline:
            break
        tested.add(config)
        if allocate(config)[0] >= best+.999:
            allocate(config,True)
    print('Shortlist evaluated',len(tested),len(cache),flush=True)


def tail_bound(kind, remaining, maximum, premium, used):
    pool = []
    for size in range(1,min(remaining,maximum)+1):
        pool.extend(idx for idx in groups[kind,size] if services[idx] not in used)
    if not pool:
        return 0., []
    ids = np.asarray(pool)
    penalties = np.minimum(duals[ids],premium).sum(axis=1)
    scores = values[ids]-penalties
    ordered = np.argsort(-scores)
    best_by_size = np.zeros(remaining+1)
    np.maximum.at(best_by_size,numbers[ids],scores)
    dp = np.zeros(remaining+1)
    for size in range(1,remaining+1):
        dp[size] = (best_by_size[1:size+1]+dp[size-1::-1]).max()
    choices = []
    for pos in ordered:
        idx = ids[pos]
        size = numbers[idx]
        if scores[pos] > 0:
            choices.append((scores[pos]+dp[remaining-size],idx))
    return dp[-1], choices


def expand(config,remaining,maximum,lower):
    if time.monotonic() >= deadline:
        return
    bound,premium = allocate(config)
    if bound >= best+.999:
        allocate(config,True)
    if not any(remaining):
        return
    used = set(services[list(config)])
    estimates = [tail_bound(kind,remaining[kind],maximum[kind],premium,used) for kind in range(2)]
    if bound+estimates[0][0]+estimates[1][0] < best+.999:
        return
    kind = int(remaining[1]>0)
    other = estimates[1-kind][0]
    for gain,idx in sorted(estimates[kind][1],reverse=True):
        if bound+gain+other < best+.999 or time.monotonic() >= deadline:
            break
        size = numbers[idx]
        if size == maximum[kind] and idx <= lower[kind]:
            continue
        left,cap,cut = list(remaining),list(maximum),list(lower)
        left[kind] -= size
        cap[kind] = size
        cut[kind] = idx
        expand(config+(idx,),left,cap,cut)
    if kind and bound+other >= best+.999:
        expand(config,(remaining[0],0),maximum,lower)


def broader_search():
    dp = np.zeros((2,18,18))
    for kind in range(2):
        for cap in range(1,fleet[kind]+1):
            gain = max(values[groups[kind,cap]])
            for size in range(1,fleet[kind]+1):
                dp[kind,cap,size] = dp[kind,cap-1,size]
                if size >= cap:
                    dp[kind,cap,size] = max(dp[kind,cap,size],gain+dp[kind,cap,size-cap])
    residual = fleet[services%2]-numbers
    extra = dp[services%2,numbers,residual]
    total = values+extra
    candidates = []
    second = np.flatnonzero(services%2 == 1)
    for first in np.flatnonzero(services%2 == 0):
        pool = second[total[first]+total[second] >= best+.999]
        if not len(pool):
            continue
        penalties = np.minimum(duals[pool],duals[first]).sum(axis=1)
        bounds = total[first]+total[pool]-penalties
        for pos in np.flatnonzero(bounds >= best+.999):
            other = pool[pos]
            priority = bounds[pos]-.22*(extra[first]+extra[other])
            candidates.append((priority,bounds[pos],first,other))
    print('Fleet search',len(candidates),flush=True)
    for pos,(_,bound,first,second) in enumerate(sorted(candidates,reverse=True)):
        if time.monotonic() >= deadline:
            return
        if bound < best+.999:
            continue
        pair = (first,second)
        left = residual[list(pair)]
        limits = numbers[list(pair)]
        expand(pair,left,limits,pair)
        if len(cache)>2500:
            cache.clear()
        if pos%100==0:
            print('Pairs processed',pos,round(time.monotonic()-started,1),flush=True)


run()
broader_search()
print('Final',best,len(cache),round(time.monotonic()-started,2),flush=True)
