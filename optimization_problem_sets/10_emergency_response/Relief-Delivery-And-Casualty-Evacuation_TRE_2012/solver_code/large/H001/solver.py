"""Construct and improve a feasible road-level disaster relief plan.

Each internal route pools the independent cargo and patient capacities of
integer vehicle departures. The exporter builds the original arc variables,
allocates the exact global supplies and hospital loads, and verifies them.
"""

import os
import sys
import time

START = time.monotonic()
try:
    BUDGET = int(os.environ['ORTOPIA_SECONDS_LEFT'])
except KeyError:
    BUDGET = 3500
DEADLINE = START + BUDGET
for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import base64
import io
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import dijkstra, maximum_flow


def log(*args):
    print(f'[{time.monotonic() - START:7.2f}s]', *args, file=sys.stderr, flush=True)


def remaining():
    return DEADLINE - time.monotonic()


class Instance:
    def __init__(self, instance_path):
        path = Path(instance_path)
        spec = json.loads(path.read_text())
        with np.load(path.parent / spec['data_file'], allow_pickle=False) as raw:
            data = dict(raw)
        self.n = spec['demand_sites']
        self.side = spec['side']
        self.g = spec['depot_roads']
        self.regend = self.g + spec['regional_roads']
        self.offset = self.n + spec['depots']
        self.nh = spec['hospitals']
        self.tail, self.head, self.w = (data[key] for key in ('tail', 'head', 'time'))
        self.ne = len(self.w)
        self.demand = data['demand'].astype(np.int64)
        self.total_aid = self.demand.sum(axis=0)
        self.injured = data['injured'].astype(np.int64)
        self.supply = data['supply'].astype(np.int64)
        self.beds = data['beds'].astype(np.int64)
        self.aid = data['aid_capacity'].astype(np.int64)
        self.patient = data['patient_capacity'].astype(np.int64)
        self.fleet = data['fleet'].astype(np.int64)
        self.neighbors = np.full((self.n, 4), -1, dtype=np.int32)
        self.regedge = np.full((self.n, 4), -1, dtype=np.int32)
        self.regcost = np.full((self.n, 4), 10000, dtype=np.int32)
        self.dir_index = {1: 0, -1: 1, self.side: 2, -self.side: 3}
        for delta, direction in self.dir_index.items():
            arcs = np.flatnonzero(self.head[self.g:self.regend] - self.tail[self.g:self.regend] == delta) + self.g
            tails = self.tail[arcs]
            self.neighbors[tails, direction] = self.head[arcs]
            self.regedge[tails, direction] = arcs
            self.regcost[tails, direction] = self.w[arcs]
        ends = self.head[self.regend:].reshape(-1, 2)
        self.direct_h = ends - self.offset
        self.direct_hcost = self.w[self.regend:].reshape(-1, 2)
        self.entry_edges = np.arange(self.n, dtype=np.int32) * 2 + self.w[:self.g].reshape(-1, 2).argmin(axis=1)
        self.prefix_cost = None
        self.hdist = None
        self.end_h = None
        self.prefix_cache = {}
        self.suffix_cache = {}

    def distances(self):
        launch = coo_matrix((np.r_[self.w[self.entry_edges], self.w[self.g:self.regend]],
                             (np.r_[np.full(self.n, self.n, dtype=np.int32), self.tail[self.g:self.regend]],
                              np.r_[self.head[self.entry_edges], self.head[self.g:self.regend]])),
                            shape=(self.n+1, self.n+1)).tocsr()
        dist, parent = dijkstra(launch, indices=self.n, return_predecessors=True)
        self.prefix_cost = dist[:self.n].astype(np.int32)
        self.prefix_parent = parent[:self.n]
        reverse = coo_matrix((self.w[self.g:],
                              (np.where(self.head[self.g:] >= self.offset,
                                        self.head[self.g:] - self.offset + self.n, self.head[self.g:]),
                               self.tail[self.g:])), shape=(self.n + self.nh,)*2).tocsr()
        self.hdist = np.empty((self.nh, self.n), dtype=np.uint16)
        for first in range(0, self.nh, 16):
            ids = np.arange(first, min(first+16, self.nh))
            dists = dijkstra(reverse, indices=ids+self.n)[:, :self.n]
            self.hdist[ids] = np.minimum(dists, 60000).astype(np.uint16)
        self.end_h = self.hdist.argmin(axis=0).astype(np.int32)
        self.end_cost = self.hdist[self.end_h, np.arange(self.n)].astype(np.int32)
        log('shortest paths computed')

    def arc(self, tail, head):
        edge = int(self.regedge[tail, self.dir_index[head-tail]])
        assert edge >= 0 and self.head[edge] == head
        return edge

    def prefix(self, node):
        known = self.prefix_cache.get(node)
        if known is not None:
            return known
        parent = int(self.prefix_parent[node])
        if parent == self.n:
            result = (int(self.entry_edges[node]),)
        else:
            result = self.prefix(parent) + (self.arc(parent, node),)
        self.prefix_cache[node] = result
        return result

    def suffix(self, node, hosp):
        key = (node, hosp)
        known = self.suffix_cache.get(key)
        if known is not None:
            return known
        dist = int(self.hdist[hosp, node])
        for slot in range(2):
            if self.direct_h[node, slot] == hosp and self.direct_hcost[node, slot] == dist:
                result = (self.regend + 2*node + slot,)
                break
        else:
            for direction in range(4):
                nxt = int(self.neighbors[node, direction])
                if nxt >= 0 and self.regcost[node, direction] + int(self.hdist[hosp, nxt]) == dist:
                    result = (int(self.regedge[node, direction]),) + self.suffix(nxt, hosp)
                    break
            else:
                raise ValueError(f'Cannot reconstruct route from {node} to hospital {hosp}')
        self.suffix_cache[key] = result
        return result

    def path_cost(self, path, hosp):
        return (int(self.prefix_cost[path[0]]) + int(self.hdist[hosp, path[-1]])
                + sum(int(self.w[self.arc(a, b)]) for a, b in zip(path, path[1:])))

    def path_arcs(self, path, hosp):
        ins = self.prefix(path[0])
        core = tuple(self.arc(a, b) for a, b in zip(path, path[1:]))
        outs = self.suffix(path[-1], hosp)
        return ins, core, outs


def make_blocks(inst):
    grid = np.arange(inst.n, dtype=np.int32).reshape(inst.side, inst.side)
    return np.stack((grid[::2, ::2], grid[::2, 1::2], grid[1::2, 1::2], grid[1::2, ::2]), axis=-1).reshape(-1, 4)


def best_block_paths(inst, blocks):
    options = np.array([[(end - 3*step + k*step) % 4 for k in range(4)]
                        for end in range(4) for step in (1, -1)])
    paths = blocks[:, options]
    costs = inst.prefix_cost[paths[:, :, 0]].copy()
    for slot in range(3):
        sn = paths[:, :, slot]
        dn = paths[:, :, slot+1]
        direct = np.where(dn-sn == 1, 0, np.where(dn-sn == -1, 1, np.where(dn-sn == inst.side, 2, 3)))
        costs += inst.regcost[sn, direct]
    opts = 2*np.arange(4)[None, :] + (costs[:, 1::2] < costs[:, ::2])
    return paths[np.arange(len(blocks))[:, None], opts], np.minimum(costs[:, ::2], costs[:, 1::2])


def owners(inst, blocks, pre_cost):
    nblocks = len(blocks)
    ni = inst.injured[blocks].sum(1)
    nopts = min(20, inst.nh)
    costs = np.empty((nblocks, nopts), dtype=np.float64)
    ids = np.empty((nblocks, nopts), dtype=np.int32)
    for lo in range(0, nblocks, 256):
        hi = min(lo+256, nblocks)
        distance = (inst.hdist[:, blocks[lo:hi]] + pre_cost[None, lo:hi, :]).min(axis=2).T
        nearest = np.argpartition(distance, nopts-1, axis=1)[:, :nopts]
        ids[lo:hi] = nearest
        costs[lo:hi] = np.take_along_axis(distance, nearest, axis=1)
    var = np.arange(ids.size, dtype=np.int32)
    source = np.repeat(np.arange(nblocks, dtype=np.int32), nopts)
    target = ids.ravel()
    cap = csr_matrix((np.ones(len(var)), (source, var)), shape=(nblocks, len(var)))
    recv = csr_matrix((np.ones(len(var)), (target, var)), shape=(inst.nh, len(var)))
    default = ids[np.arange(nblocks), costs.argmin(1)]
    for factor in (1.125, 1.08, 1.03):
        caps = np.ceil(inst.beds * factor).astype(np.int64)
        res = linprog(costs.ravel(), A_ub=cap, b_ub=ni, A_eq=recv, b_eq=caps,
                      method='highs-ipm', options={'threads':1, 'time_limit':max(4, min(100, remaining()*.15))})
        if res.x is None:
            log('owner transportation:', res.message)
            continue
        load = res.x.reshape(nblocks, -1)
        use = load.argmax(1)
        owner = np.where(load.max(1) > .1, ids[np.arange(nblocks), use], default)
        coverage = np.bincount(owner, weights=ni, minlength=inst.nh).astype(np.int64)
        for _ in range(1000):
            deficits = np.flatnonzero(coverage < inst.beds)
            if len(deficits) == 0:
                log('hospital ownership obtained; minimum slack', np.min(coverage-inst.beds))
                return owner
            changed = False
            for hosp in deficits:
                rows, cols = np.where(ids == hosp)
                good = (owner[rows] != hosp) & (coverage[owner[rows]] - ni[rows] >= inst.beds[owner[rows]])
                if np.any(good):
                    rows, cols = rows[good], cols[good]
                    old_cost = np.sum(costs[rows]*(ids[rows] == owner[rows,None]), axis=1)
                    blk = rows[np.argmin(costs[rows, cols]-old_cost)]
                    coverage[owner[blk]] -= ni[blk]
                    owner[blk] = hosp
                    coverage[hosp] += ni[blk]
                    changed = True
            if not changed:
                break
    raise RuntimeError('Could not construct hospital catchments')


def fast_master_selection(inst, owner, route_cost, tr, use, all_aids, all_pats, block, kind, cost, mat, cap):
    from scipy.optimize import minimize
    n, k = use.shape
    limit = time.monotonic()+min(54, max(12, remaining()*.35))
    # Estimate dual prices on a smooth relaxation, then solve a restricted
    # linear master. Pricing checks cover the full original column set.
    a = all_aids.astype(np.float32)
    p = all_pats.astype(np.float32)
    c = (route_cost[:,None]*tr.sum(1)).astype(np.float32)
    m = np.asarray(tr,dtype=np.float32)
    restrict = np.where(use, 0, -1e7).astype(np.float32)
    budgets = np.r_[inst.beds, inst.supply.sum(), -cap[-3:]].astype(np.float64)
    weights = np.r_[np.full(inst.nh,8.),1.,1.8,1.8,1.8]
    x = np.r_[np.full(inst.nh,1.2),4.0,6.,0.,0.]
    for temperature, niter in ((6.0,60),(1.25,75)):
        if time.monotonic()>limit-6:
            break
        def dual_function(z):
            price = z*weights
            phi = ((price[-4]*a + price[owner,None].astype(np.float32)*p) - c
                   -(m@price[-3:].astype(np.float32))[None,:] + restrict)
            top = np.maximum(0,phi.max(1))
            np.exp((phi-top[:,None])/temperature,out=phi)
            norm = phi.sum(1,dtype=np.float64) + np.exp(-top/temperature)
            objective = (top.sum(dtype=np.float64) + temperature*np.log(norm).sum() - budgets@price)/n
            phi /= norm[:,None]
            reg = np.bincount(owner, weights=(phi*p).sum(1,dtype=np.float64),minlength=inst.nh)
            stock = np.sum(phi*a,dtype=np.float64)
            fleet = -phi.sum(0,dtype=np.float64)@m
            gradient = (np.r_[reg,stock,fleet]-budgets)*weights/n
            return objective,gradient
        opt = minimize(dual_function,x,jac=True,method='L-BFGS-B',bounds=[(0,None)]*len(x),
                       options={'maxiter':niter,'ftol':1e-9,'gtol':5e-5,'maxls':15,'maxcor':12})
        x = opt.x
    price = x*weights
    scores = a*price[-4] + p*price[owner,None] - c - m@price[-3:]
    scores[~use] = -1e7
    minbest = np.partition(scores, -min(7,k), axis=1)[:,-min(7,k)]
    shortlist = scores[block,kind] >= minbest[block]-.001
    res = None
    for attempt in range(4):
        available = min(limit-time.monotonic(), remaining()-11)
        if available < 3 or (res is not None and available<6):
            break
        ids = np.flatnonzero(shortlist)
        log('restricted initial master',n,len(ids))
        ans = linprog(cost[ids],A_ub=mat[:,ids],b_ub=cap,method='highs-ipm',
                      options={'threads':1, 'time_limit':max(2,min(48,available))})
        if ans.x is None:
            if attempt == 0:
                minbest = np.partition(scores, -min(13,k), axis=1)[:,-min(13,k)]
                shortlist |= scores[block,kind] >= minbest[block]-.001
                continue
            break
        res = ans
        chosen = ids
        dual = ans.ineqlin.marginals
        reduced = cost - dual[block] + dual[n+owner[block]]*all_pats[block,kind]
        reduced += dual[-4]*all_aids[block,kind] - tr[kind] @ dual[-3:]
        improvements = (~shortlist)&(reduced < -.001)
        if not np.any(improvements):
            break
        shortlist |= improvements
    if res is not None:
        alloc = np.zeros(len(cost))
        alloc[chosen] = res.x
        res.x = alloc
    return res


def initial_master(inst, blocks, owner, route_cost):
    nblocks = len(blocks)
    tr = np.asarray([t for t in itertools.product(range(6), repeat=3) if 0 < sum(t) <= 5], dtype=np.int64)
    aidcaps = tr @ inst.aid
    pcaps = tr @ inst.patient
    want_aid = inst.total_aid[blocks].sum(1)
    want_pat = inst.injured[blocks].sum(1)
    use = np.ones((nblocks, len(tr)), dtype=bool)
    for mode in range(3):
        use &= ((tr[:, mode] == 0) | (aidcaps[None, :] - inst.aid[mode] < want_aid[:, None])
                | (pcaps[None, :] - inst.patient[mode] < want_pat[:, None]))
    block, kind = (array.astype(np.int32) for array in np.nonzero(use))
    all_aids = np.minimum(want_aid[:,None], aidcaps[None,:])
    all_pats = np.minimum(want_pat[:,None], pcaps[None,:])
    aids = all_aids[block,kind]
    pats = all_pats[block,kind]
    cost = route_cost[block] * tr[kind].sum(1)
    num = len(block)
    var = np.arange(num, dtype=np.int32)
    nrows = nblocks + inst.nh + 4
    mat = coo_matrix((np.concatenate((np.ones(num), -pats, -aids, *tr[kind].T)),
                     (np.concatenate((block, nblocks+owner[block], np.full(num, nrows-4),
                                      np.repeat(np.arange(nrows-3, nrows), num))), np.tile(var, 6))),
                     shape=(nrows,num)).tocsc()
    log('initial master LP', nrows, num)
    for margin in (850, 450, 100):
        cap = np.r_[np.ones(nblocks), -inst.beds, -inst.supply.sum(), inst.fleet-margin]
        result = fast_master_selection(inst,owner,route_cost,tr,use,all_aids,all_pats,block,kind,cost,mat,cap)
        if result is None:
            result = linprog(cost, A_ub=mat, b_ub=cap, method='highs-ipm',
                             options={'threads':1, 'time_limit':max(5, min(600, remaining()-20))})
        log('master solver status', result.message)
        if result.x is None:
            continue
        trip_count = np.stack([np.bincount(block, weights=result.x*tr[kind, mode], minlength=nblocks)
                               for mode in range(3)], axis=1)
        trips = np.ceil(np.maximum(0, trip_count-1e-5)).astype(np.int64)
        if np.any(trips.sum(axis=0) > inst.fleet):
            continue
        aid = np.minimum(want_aid, trips @ inst.aid)
        pat = np.minimum(want_pat, trips @ inst.patient)
        if aid.sum() >= inst.supply.sum() and np.all(np.bincount(owner, weights=pat, minlength=inst.nh) >= inst.beds):
            log('initial LP cost', round(result.fun), 'rounded', np.dot(route_cost, trips.sum(1)),
                'fleet', trips.sum(0), 'aid coverage', aid.sum(),
                'prices', -result.ineqlin.marginals[-4:])
            return trips, result.ineqlin.marginals[nblocks:]
    raise RuntimeError('Could not construct integral initial fleet assignment')


class Route:
    __slots__ = ('path', 'hosp', 'trips', 'aid', 'pat', 'cost')

    def __init__(self, path, hosp, trips, aid, pat, cost):
        self.path = tuple(int(node) for node in path)
        self.hosp = int(hosp)
        self.trips = tuple(int(count) for count in trips)
        self.aid = tuple(int(load) for load in aid)
        self.pat = tuple(int(load) for load in pat)
        self.cost = int(cost)


def consume(caps, amount):
    caps = np.asarray(caps, dtype=np.int64)
    return np.maximum(0, np.minimum(caps, amount - (np.cumsum(caps)-caps)))


def create_initial(inst):
    blocks = make_blocks(inst)
    options, pre_cost = best_block_paths(inst, blocks)
    owner = owners(inst, blocks, pre_cost)
    cost = pre_cost + inst.hdist[owner[:, None], blocks]
    best = cost.argmin(axis=1)
    paths = options[np.arange(len(blocks)), best]
    cost = cost[np.arange(len(blocks)), best]
    trips, prices = initial_master(inst, blocks, owner, cost)
    routes = []
    for path, hosp, count, charge in zip(paths, owner, trips, cost):
        if count.sum() > 0:
            ordered_aid = inst.total_aid[path]
            ordered_pat = inst.injured[path]
            route_aid = consume(ordered_aid, int(count @ inst.aid))
            route_pat = consume(ordered_pat, int(count @ inst.patient))
            routes.append(Route(path, hosp, count, route_aid, route_pat, charge))
    return routes, owner, prices


def commodity_assignment(inst, covered):
    n = inst.n
    src = n + 3
    dst = n + 4
    nodes = np.arange(n, dtype=np.int32)
    graph = csr_matrix((np.r_[covered, inst.demand.ravel(), inst.supply],
                        (np.r_[nodes, np.repeat(n+np.arange(3), n), [src]*3],
                         np.r_[np.full(n, dst), np.tile(nodes, 3), n+np.arange(3)])), shape=(n+5,n+5))
    flow = maximum_flow(graph, src, dst)
    if flow.flow_value != inst.supply.sum():
        raise ValueError(f'Insufficient commodity coverage: {flow.flow_value}')
    return flow.flow[n:n+3, :n].toarray().astype(np.int64)


def export(inst, routes, output):
    covered_aid = np.zeros(inst.n, dtype=np.int64)
    covered_patient = np.zeros(inst.n, dtype=np.int64)
    hosp_capacity = np.zeros(inst.nh, dtype=np.int64)
    for route in routes:
        for node, aid, pat in zip(route.path, route.aid, route.pat):
            covered_aid[node] += aid
            covered_patient[node] += pat
            hosp_capacity[route.hosp] += pat
    assert np.all(covered_aid <= inst.total_aid) and np.all(covered_patient <= inst.injured)
    assert np.all(hosp_capacity >= inst.beds)
    left_aid = commodity_assignment(inst, covered_aid)
    left_beds = inst.beds.copy()
    goods = np.zeros((3, inst.regend), dtype=np.float64)
    casualties = np.zeros(inst.ne-inst.g, dtype=np.int64)
    trips = np.zeros((3, inst.ne), dtype=np.int64)
    unmet_goods = inst.demand.copy()
    unmet_patients = inst.injured.copy()
    for route in routes:
        prefix, internal, suffix = inst.path_arcs(route.path, route.hosp)
        for edge in prefix + internal + suffix:
            trips[:, edge] += route.trips
        by_node = np.zeros((len(route.path), 3), dtype=np.int64)
        by_patient = []
        for slot, (node, aid, pat) in enumerate(zip(route.path, route.aid, route.pat)):
            for commodity in range(3):
                qty = min(aid, left_aid[commodity,node])
                by_node[slot, commodity] = qty
                aid -= qty
                left_aid[commodity,node] -= qty
                unmet_goods[commodity,node] -= qty
            qty = min(pat, left_beds[route.hosp])
            left_beds[route.hosp] -= qty
            unmet_patients[node] -= qty
            by_patient.append(qty)
        current_goods = by_node.sum(axis=0)
        current_pat = 0
        for edge in prefix:
            goods[:, edge] += current_goods
        for slot, edge in enumerate(internal):
            current_goods -= by_node[slot]
            current_pat += by_patient[slot]
            goods[:, edge] += current_goods
            casualties[edge-inst.g] += current_pat
        current_pat += by_patient[-1]
        for edge in suffix:
            casualties[edge-inst.g] += current_pat
    assert not np.any(left_aid) and not np.any(left_beds)
    is_source = inst.tail[:inst.g] - inst.n
    release = np.stack([np.bincount(is_source, weights=row[:inst.g], minlength=inst.offset-inst.n) for row in goods])
    data = dict(goods=goods, casualties=casualties, trips=trips, unmet_goods=unmet_goods.astype(np.float64),
                unmet_patients=unmet_patients.astype(np.float64), release=release)
    score = validate(inst, data)
    log('verified objective', score, 'fleet', trips[:, :inst.g].sum(1))
    buffer = io.BytesIO()
    np.savez_compressed(buffer, **data)
    tmp = str(output) + '.tmp'
    with open(tmp,'w') as file:
        json.dump(dict(objective=score, npz_base64=base64.b64encode(buffer.getvalue()).decode('ascii')), file)
    os.replace(tmp, output)
    return score


def validate(inst, data):
    trips, goods, pats, ug, up, rel = (data[n] for n in ('trips','goods','casualties','unmet_goods','unmet_patients','release'))
    for array in data.values():
        assert np.all(np.isfinite(array)) and np.all(array >= 0)
    assert np.all(trips == np.rint(trips)) and np.all(pats == np.rint(pats))
    assert np.all(trips[:, :inst.g].sum(1) <= inst.fleet)
    assert np.all(goods.sum(0) <= inst.aid @ trips[:, :inst.regend])
    assert np.all(pats <= inst.patient @ trips[:, inst.g:])
    nb = inst.offset + inst.nh
    def net(values, start, end):
        return (np.bincount(inst.head[start:end], weights=values, minlength=nb)
                - np.bincount(inst.tail[start:end], weights=values, minlength=nb))
    for line in trips:
        assert np.all(net(line, 0, inst.ne)[:inst.n] == 0)
    for commodity, line in enumerate(goods):
        balance = net(line, 0, inst.regend)
        assert np.array_equal(balance[:inst.n] + ug[commodity], inst.demand[commodity])
        assert np.all(-balance[inst.n:inst.offset] <= rel[commodity])
    assert np.array_equal(ug.sum(1), inst.demand.sum(1)-inst.supply)
    assert np.all(rel.sum(1) <= inst.supply)
    balance = net(pats, inst.g, inst.ne)
    assert np.array_equal(-balance[:inst.n] + up, inst.injured)
    assert np.all(balance[inst.offset:] <= inst.beds)
    assert up.sum() == inst.injured.sum() - inst.beds.sum()
    return int(trips.sum(0) @ inst.w.astype(np.int64))


class Plan:
    def __init__(self, inst, routes):
        self.inst = inst
        self.routes = {}
        self.refs = [set() for _ in range(inst.n)]
        self.aid = np.zeros(inst.n, dtype=np.int64)
        self.pat = np.zeros(inst.n, dtype=np.int64)
        self.hosps = np.zeros(inst.nh, dtype=np.int64)
        self.fleet = np.zeros(3, dtype=np.int64)
        self.cost = 0
        self.index = 0
        all_masks = np.arange(1, 8)[:, None] & (1 << np.arange(3)) > 0
        self.subset_demand = all_masks.astype(np.int64) @ inst.demand
        self.subset_supply = all_masks.astype(np.int64) @ inst.supply
        self.subset_covered = np.zeros(7, dtype=np.int64)
        for route in routes:
            self.add(route)

    def change(self, key, route, sign):
        old = [self.aid[node] for node in route.path]
        for node, aid, pat in zip(route.path, route.aid, route.pat):
            self.aid[node] += sign*aid
            self.pat[node] += sign*pat
            if sign == 1:
                self.refs[node].add(key)
            else:
                self.refs[node].remove(key)
        self.hosps[route.hosp] += sign*sum(route.pat)
        self.fleet += sign*np.asarray(route.trips)
        self.cost += sign*route.cost*sum(route.trips)
        self.subset_covered += (np.minimum(self.subset_demand[:, route.path], self.aid[list(route.path)])
                                - np.minimum(self.subset_demand[:, route.path], old)).sum(axis=1)

    def add(self, route):
        key = self.index
        self.index += 1
        self.routes[key] = route
        self.change(key, route, 1)

    def remove(self, key):
        route = self.routes.pop(key)
        self.change(key, route, -1)

    def intersect(self, cells):
        allowed = set(cells)
        used = set().union(*(self.refs[p] for p in cells))
        return sorted(key for key in used if all(p in allowed for p in self.routes[key].path))


class PathFactory:
    def __init__(self, inst):
        self.inst = inst
        self.structures = {}

    def structure(self, norm, maxlen):
        key = (norm, maxlen)
        if key not in self.structures:
            paths = []
            nx = [[i for i,y in enumerate(norm) if abs(x[0]-y[0])+abs(x[1]-y[1]) == 1] for x in norm]
            def extend(path, mask):
                paths.append((path, mask))
                if len(path) < maxlen:
                    for node in nx[path[-1]]:
                        if mask & (1 << node) == 0:
                            extend(path+(node,), mask|(1 << node))
            for item in range(len(norm)):
                extend((item,), 1 << item)
            core = np.zeros((len(paths), maxlen-1), dtype=np.int32)
            dirs = np.full_like(core, 4)
            first = []
            last = []
            mask = []
            for i,(path, mm) in enumerate(paths):
                mask.append(mm)
                first.append(path[0])
                last.append(path[-1])
                for j,(a,b) in enumerate(zip(path,path[1:])):
                    core[i,j] = a
                    delta = (norm[b][0]-norm[a][0])*self.inst.side + norm[b][1]-norm[a][1]
                    dirs[i,j] = self.inst.dir_index[delta]
            mask = np.asarray(mask)
            sort = np.argsort(mask, kind='stable')
            mask = mask[sort]
            mstart = np.r_[0, np.flatnonzero(mask[1:] != mask[:-1])+1]
            maxind = np.repeat(mstart[::-1], np.diff(np.r_[mstart,len(mask)])[::-1])[::-1]
            self.structures[key] = (tuple(paths[i][0] for i in sort), mask, np.asarray(first)[sort],
                                    np.asarray(last)[sort], core[sort], dirs[sort], mstart, maxind)
        return self.structures[key]

    def get(self, cells, options, aid_avail, pat_avail, old, maxlen, limited):
        inst = self.inst
        xy = np.asarray([(p//inst.side, p%inst.side) for p in cells])
        norm = tuple(map(tuple, xy-xy.min(axis=0)))
        paths, mask, first, last, core, dirs, mstart, maxind = self.structure(norm, maxlen)
        edge_w = np.column_stack((inst.regcost[np.asarray(cells)], np.zeros(len(cells), dtype=np.int32)))
        pre = inst.prefix_cost[np.asarray(cells)[first]] + edge_w[core, dirs].sum(axis=1)
        nodes = np.asarray(cells)[last]
        options = sorted(set(options))
        ends = inst.hdist[np.asarray(options)[:, None], nodes].astype(np.int32)
        nearest = inst.end_cost[nodes]
        charge = np.vstack((pre[None, :] + ends, pre+nearest))
        cmin = np.minimum.reduceat(charge, mstart, axis=1)
        repeated = cmin[:, np.searchsorted(mstart, maxind)]
        pos = np.minimum.reduceat(np.where(charge == repeated, np.arange(len(paths))[None, :], len(paths)), mstart, axis=1)
        aidpot = np.zeros(len(paths), dtype=np.int64)
        patpot = np.zeros(len(paths), dtype=np.int64)
        for idx in range(len(cells)):
            bit = mask & (1 << idx) != 0
            aidpot += aid_avail[idx]*bit
            patpot += pat_avail[idx]*bit
        route_dict = {}
        max_paths = max(28, limited//(3+2*min(maxlen, 5)))
        flat = pos.ravel()
        score = (charge[np.repeat(np.arange(len(options)+1), pos.shape[1]), flat]
                 - 1.6*np.minimum(aidpot[flat], 37) - 3.7*np.minimum(patpot[flat], 16))
        keep = min(len(flat), max_paths)
        cho = np.argpartition(score, keep-1)[:keep]
        mandatory = list(np.flatnonzero(((mask[flat] & (mask[flat]-1)) == 0)))
        for flat_idx in itertools.chain(cho, mandatory):
            hrow = flat_idx // pos.shape[1]
            pidx = flat[flat_idx]
            hosp = options[hrow] if hrow < len(options) else int(inst.end_h[nodes[pidx]])
            path = paths[pidx]
            if patpot[pidx] == 0:
                hosp = int(inst.end_h[nodes[pidx]])
                charge_now = int(pre[pidx] + inst.end_cost[nodes[pidx]])
            else:
                charge_now = int(charge[hrow, pidx])
            if aidpot[pidx]+patpot[pidx] > 0:
                route_dict[path, hosp] = charge_now
        old_data = {}
        inverse = {node:i for i,node in enumerate(cells)}
        for route in old:
            path = tuple(inverse[p] for p in route.path)
            key = (path, route.hosp)
            route_dict[key] = route.cost
            if key in old_data:
                prev = old_data[key]
                old_data[key] = tuple(np.asarray(a)+b for a,b in zip(prev, (route.trips,route.aid,route.pat)))
            else:
                old_data[key] = (route.trips,route.aid,route.pat)
        return route_dict, old_data


def pack_model(inst, cells, route_dict, old_data, aid_avail, pat_avail, aids_min, patient_min, fleet_cap):
    n = len(cells)
    hlist = tuple(sorted(patient_min))
    hpos = {h: 2*n+1+i for i,h in enumerate(hlist)}
    fleet_row = 2*n+1+len(hlist)
    cap = list(aid_avail) + list(pat_avail) + [-aids_min]
    cap += [-patient_min[h] for h in hlist] + list(fleet_cap)
    obj, ub, vint, warm, rid, cid, coeff = [], [], [], [], [], [], []
    idxs = []
    regrow = fleet_row+3
    for (path, hosp), charge in route_dict.items():
        t0 = len(obj)
        delta = len(path)
        g0 = t0+3
        p0 = g0+delta
        amax = sum(aid_avail[i] for i in path)
        pmax = sum(pat_avail[i] for i in path)
        if p0+delta > 1950:
            continue
        obj += [charge]*3 + [0]*delta*2
        ub += [min(int(fleet_cap[v]), max(0, (amax+int(inst.aid[v])-1)//int(inst.aid[v]),
                                        (pmax+int(inst.patient[v])-1)//int(inst.patient[v]))) for v in range(3)]
        ub += [int(aid_avail[i]) for i in path] + [int(pat_avail[i]) for i in path]
        vint += [True]*3 + [False]*delta*2
        wd = old_data.get((path,hosp))
        warm += [0]*(3+delta*2) if wd is None else list(wd[0])+list(wd[1])+list(wd[2])
        for v in range(3):
            rid.extend((fleet_row+v, regrow, regrow+1))
            cid.extend((t0+v,)*3)
            coeff.extend((1, -int(inst.aid[v]), -int(inst.patient[v])))
        for j, i in enumerate(path):
            rid.extend((i, regrow, 2*n, n+i, regrow+1))
            cid.extend((g0+j, g0+j, g0+j, p0+j, p0+j))
            coeff.extend((1,1,-1,1,1))
            if hosp in hpos:
                rid.append(hpos[hosp])
                cid.append(p0+j)
                coeff.append(-1)
        cap.extend((0,0))
        regrow += 2
        idxs.append((t0,g0,p0,p0+delta,path,hosp,charge))
    mat = csr_matrix((coeff,(rid,cid)), shape=(len(cap),len(obj)), dtype=np.float64)
    return (mat, np.asarray(cap, dtype=np.float64), np.asarray(obj, dtype=np.float64),
            np.asarray(ub, dtype=np.float64), np.asarray(vint), np.asarray(warm,dtype=np.float64), idxs)


def integral_load(inst, idxs, chosen, aid_avail, pat_avail, patient_min):
    n = len(aid_avail)
    k = len(chosen)
    source, sink = n+k, n+k+1
    outputs = []
    for load_avail, per_trip, is_pat in [(aid_avail,inst.aid,False),(pat_avail,inst.patient,True)]:
        hospital_list = dict.fromkeys([idxs[i][5] for i,_ in chosen])
        src, dst, cap = [], [], []
        hmap = {h:sink+1+j for j,h in enumerate(hospital_list)}
        nrows = n+k+2+len(hmap)
        for j,(i, t) in enumerate(chosen):
            path = idxs[i][4]
            starts = hmap[idxs[i][5]] if is_pat else source
            src.append(starts); dst.append(n+j); cap.append(int(np.dot(per_trip, t)))
            for node in path:
                src.append(n+j); dst.append(node); cap.append(int(load_avail[node]))
        for node, val in enumerate(load_avail):
            src.append(node); dst.append(sink); cap.append(int(val))
        if is_pat:
            for hosp, node in hmap.items():
                src.append(source); dst.append(node); cap.append(int(patient_min.get(hosp,0)))
        graph = csr_matrix((np.asarray(cap,dtype=np.int64),(src,dst)),shape=(nrows,nrows))
        flow = maximum_flow(graph,source,sink)
        if is_pat:
            if flow.flow_value != sum(patient_min.values()):
                return None
            graph = (graph-flow.flow).tolil()
            for node in hmap.values():
                graph[source,node] = int(np.sum(load_avail))
            extra = maximum_flow(graph.tocsr(),source,sink)
            fmat = flow.flow + extra.flow
        else:
            fmat = flow.flow
        outs = fmat[n:n+k,:n].toarray()
        outputs.append([tuple(outs[j,list(idxs[i][4])]) for j,(i,t) in enumerate(chosen)])
    return outputs


def local_window(plan, factory, gp, env, cells, keys, owner, seconds, maxlen, radius, pricing=None):
    inst = plan.inst
    if not keys and pricing is None:
        return False
    old = [plan.routes[key] for key in keys]
    cell_array = np.asarray(cells, dtype=np.int32)
    old_aid = np.zeros(len(cells), dtype=np.int64)
    old_pat = np.zeros(len(cells), dtype=np.int64)
    old_fleet = np.zeros(3,dtype=np.int64)
    old_cost = 0
    old_h = {}
    inv = {p:i for i,p in enumerate(cells)}
    for route in old:
        idx = [inv[p] for p in route.path]
        old_aid[idx] += route.aid
        old_pat[idx] += route.pat
        old_fleet += route.trips
        old_h[route.hosp] = old_h.get(route.hosp,0) + sum(route.pat)
        old_cost += route.cost * sum(route.trips)
    if old_cost <= 0 and pricing is None:
        return False
    fixed_aid = plan.aid[cell_array]-old_aid
    fixed_pat = plan.pat[cell_array]-old_pat
    aa = inst.total_aid[cell_array]-fixed_aid
    pp = inst.injured[cell_array]-fixed_pat
    total_needed = int(max(0, old_aid.sum() - (plan.subset_covered[-1]-plan.subset_supply[-1])))
    pat_min = {h:int(max(0,inst.beds[h]-(plan.hosps[h]-p))) for h,p in old_h.items()}
    pat_min = {h:p for h,p in pat_min.items() if p > 0}
    least = np.minimum(old_fleet + radius, inst.fleet-plan.fleet+old_fleet)
    fc = np.minimum(least, sum(old_fleet)+2)
    if pricing is not None:
        total_needed = 0
        pat_min = {}
        fc = np.minimum(old_fleet + radius, sum(old_fleet)+2+len(cells)//4)
    block_idx = cell_array//(2*inst.side)*(inst.side//2) + (cell_array%inst.side)//2
    options = set(old_h) | set(map(int,owner[block_idx]))
    if len(options) == 0:
        options = {int(inst.end_h[cells[0]])}
    if len(options) > 6:
        options = set(old_h)
    candidates, prior = factory.get(cells, options, aa, pp, old, maxlen, 1330)
    if not candidates:
        return False
    candidates = dict(list((key,c) for key,c in candidates.items() if key in prior)
                      + list((key,c) for key,c in candidates.items() if key not in prior)[:100])
    mat, rhs, obj, ub, isint, warm, idxs = pack_model(inst,cells,candidates,prior,aa,pp,total_needed,pat_min,fc)
    obj_price = obj.copy()
    load_bonus = np.zeros(len(obj))
    for t0,g0,p0,end,path,hosp,cost in idxs:
        load_bonus[g0:p0] = .007
        load_bonus[p0:end] = .009
    obj_price -= load_bonus
    if pricing is not None:
        for t0,g0,p0,end,path,hosp,cost in idxs:
            obj_price[t0:g0] += pricing[-3:]
            obj_price[g0:p0] -= pricing[-4]
            obj_price[p0:end] -= pricing[hosp]
    with gp.Model(env=env) as model:
        model.Params.TimeLimit = seconds
        model.Params.MIPGap = .001
        model.Params.MIPFocus = 1
        variables = model.addMVar(len(obj), lb=0., ub=ub, obj=obj_price, vtype=np.where(isint,'I','C'))
        model.addMConstr(mat, variables, '<', rhs)
        variables.Start = np.minimum(warm,ub)
        model.optimize()
        if model.SolCount == 0:
            return False
        sol = variables.X
    int_sol = np.rint(sol).astype(np.int64)
    new_cost = int(obj @ int_sol)
    if new_cost > old_cost and pricing is None:
        return False
    chosen = [(i,tuple(int_sol[t0:g0])) for i,(t0,g0,p0,end,path,hosp,cost) in enumerate(idxs)
              if np.any(int_sol[t0:g0])]
    if np.any(mat @ int_sol > rhs + 1e-5):
        rounded = integral_load(inst, idxs, chosen, aa, pp, pat_min)
        if rounded is None:
            return False
        for (i,_), aid, pat in zip(chosen,*rounded):
            t0,g0,p0,end,path,hosp,cost = idxs[i]
            int_sol[g0:p0] = aid
            int_sol[p0:end] = pat
        if np.any(mat @ int_sol > rhs + 1e-5):
            return False
    new_aid = np.zeros(len(cells),dtype=np.int64)
    new_pat = np.zeros(len(cells),dtype=np.int64)
    new_h = dict.fromkeys(old_h,0)
    for i,tt in chosen:
        t0,g0,p0,end,path,hosp,cost = idxs[i]
        new_aid[list(path)] += int_sol[g0:p0]
        new_pat[list(path)] += int_sol[p0:end]
        new_h[hosp] = new_h.get(hosp,0) + int(int_sol[p0:end].sum())
    if pricing is not None:
        if obj_price @ int_sol > obj_price @ warm + .005:
            return False
        replacement = []
        for i,tt in chosen:
            t0,g0,p0,end,path,hosp,cost = idxs[i]
            replacement.append(Route([cells[j] for j in path],hosp,tt,int_sol[g0:p0],int_sol[p0:end],cost))
        return replacement, new_aid, new_h, int_sol[isint].reshape(-1,3).sum(axis=0), new_cost
    if new_cost == old_cost and (new_aid.sum() + new_pat.sum() < old_aid.sum() + old_pat.sum() + 1):
        return False
    delta = (np.minimum(plan.subset_demand[:,cell_array], fixed_aid+new_aid)
             - np.minimum(plan.subset_demand[:,cell_array], fixed_aid+old_aid)).sum(axis=1)
    if np.any(plan.subset_covered + delta < plan.subset_supply):
        return False
    for key in keys:
        plan.remove(key)
    for i,tt in chosen:
        t0,g0,p0,end,path,hosp,cost = idxs[i]
        plan.add(Route([cells[j] for j in path],hosp,tt,int_sol[g0:p0],int_sol[p0:end],cost))
    return True


def windows(inst, height, width, roff, coff):
    row_breaks = sorted({0,inst.side,*range(roff,inst.side,height)})
    col_breaks = sorted({0,inst.side,*range(coff,inst.side,width)})
    return [tuple(r*inst.side+c for r in range(a,b) for c in range(d,e))
            for a,b in zip(row_breaks,row_breaks[1:]) for d,e in zip(col_breaks,col_breaks[1:])]


def native_mip(mat, lower, upper, cost, bound_lo, bound_up, warm, seconds):
    from scipy.optimize._highspy._core import (_Highs, HighsLp, HighsVarType,
                                               HighsSparseMatrix, MatrixFormat)
    highs = _Highs()
    highs.setOptionValue('output_flag', False)
    highs.setOptionValue('threads', 1)
    highs.setOptionValue('time_limit', float(max(.2,seconds)))
    highs.setOptionValue('mip_rel_gap', .002)
    model = HighsLp()
    model.num_col_, model.num_row_ = mat.shape[1], mat.shape[0]
    model.col_cost_ = cost
    model.col_lower_ = bound_lo
    model.col_upper_ = bound_up
    model.row_lower_ = lower
    model.row_upper_ = upper
    model.integrality_ = [HighsVarType.kInteger] * len(cost)
    sparse = HighsSparseMatrix()
    mat = mat.tocsc()
    sparse.format_ = MatrixFormat.kColwise
    sparse.num_col_, sparse.num_row_ = model.num_col_, model.num_row_
    sparse.start_ = mat.indptr.astype(np.int32,copy=False)
    sparse.index_ = mat.indices.astype(np.int32,copy=False)
    sparse.value_ = mat.data.astype(np.float64,copy=False)
    model.a_matrix_ = sparse
    highs.passModel(model)
    if warm is not None:
        highs.setSolution(len(warm),np.arange(len(warm),dtype=np.int32),np.asarray(warm,dtype=np.float64))
    highs.run()
    sol = highs.getSolution()
    if not sol.value_valid:
        return None
    vals = np.asarray(sol.col_value)
    x = np.rint(vals).astype(np.int64)
    flow = mat @ x
    if not np.all(x >= bound_lo-1e-5) or not np.all(x <= bound_up+1e-5):
        return None
    if not np.all(flow >= lower-1e-5) or not np.all(flow <= upper+1e-5):
        return None
    return x


def window_summary(plan,cells,keys):
    n = len(cells)
    inv = {p:i for i,p in enumerate(cells)}
    aid = np.zeros(n,dtype=np.int64)
    h = {}
    fleet = np.zeros(3,dtype=np.int64)
    cost = 0
    for key in keys:
        route = plan.routes[key]
        aid[[inv[node] for node in route.path]] += route.aid
        h[route.hosp] = h.get(route.hosp,0) + sum(route.pat)
        fleet += route.trips
        cost += route.cost*sum(route.trips)
    return aid,h,fleet,cost


def select_exchanges(plan, records, outputs, prices):
    if len(records) < 10:
        return prices
    inst = plan.inst
    nreal = inst.nh+10
    cost = []
    ii, jj, vv = [], [], []
    group_ids = []
    all_groups = [[] for _ in records]
    upper = list(plan.hosps-inst.beds) + list(plan.subset_covered-plan.subset_supply) + list(inst.fleet-plan.fleet)
    for group,(choices, data) in enumerate(records):
        if len(choices) > 1:
            row = len(upper)
            upper.append(1)
        else:
            row = None
        for ids, vals, change in data:
            col = len(cost)
            if row is not None:
                ii.append(row); jj.append(col); vv.append(1)
            for i, value in zip(ids,vals):
                if value:
                    ii.append(i); jj.append(col); vv.append(int(value))
            cost.append(change)
            group_ids.append(group)
            all_groups[group].append(col)
    mat = csr_matrix((np.asarray(vv,dtype=np.float64),(ii,jj)),shape=(len(upper),len(cost)))
    n = len(cost)
    cost = np.array(cost,dtype=np.float64)
    upper = np.array(upper,dtype=np.float64)
    lower = np.full(len(upper),-np.inf)
    log('exchange master LP',len(upper),n)
    res = linprog(cost,A_ub=mat,b_ub=upper,bounds=(0,1),method='highs-ipm',
                  options={'threads':1, 'time_limit':min(50,max(3,remaining()*.11))})
    if res.x is None:
        log('exchange LP:',res.message)
        return prices
    shadow = -res.ineqlin.marginals
    new_prices = np.r_[shadow[:inst.nh], shadow[inst.nh+6:inst.nh+10]]
    new_prices = .72*new_prices + .28*prices
    log('exchange LP gain',round(-res.fun,1),'fractionals',int(np.sum(np.abs(res.x-np.rint(res.x))>1e-5)),
        'prices',np.rint(new_prices[-4:]).astype(int))
    if res.fun > -1 or remaining() < 25:
        return new_prices
    best = np.zeros(n,dtype=np.int64)
    int_x = np.rint(res.x).astype(np.int64)
    frac = np.abs(res.x-int_x)>1e-5
    # Fix LP-integral groups, except for fractional groups and low reduced-cost
    # alternatives involved in their constraints. Expand the repair set if needed.
    group_ids = np.asarray(group_ids,dtype=np.int32)
    frac_groups = np.unique(group_ids[frac])
    col_costs = cost + np.asarray(mat[:nreal,:].T @ shadow[:nreal]).ravel()
    regrets = np.empty(n,dtype=np.float64)
    for cols in all_groups:
        a = col_costs[cols]
        reference = min(0,a.min())
        active = int_x[cols].nonzero()[0]
        if len(active):
            regrets[cols] = np.maximum(0,a-reference)
            regrets[cols[active[0]]] = max(0,-reference)
        else:
            regrets[cols] = np.maximum(0,a-reference)
    relevant = np.zeros(n,dtype=bool)
    rmat = mat[:inst.nh,:]
    at_risk = np.flatnonzero(np.asarray(abs(rmat[:,frac]).sum(axis=1)).ravel()>0)
    if len(at_risk):
        relevant = np.asarray(abs(rmat[at_risk,:]).sum(axis=0)).ravel()>0
    for width, seconds in ((900,9),(2500,19),(6500,32),(n,65)):
        available = remaining()-20
        if available < 4:
            break
        rank = regrets + np.where(relevant,0,4.)
        keep = np.argpartition(rank,min(n-1,width-1))[:min(n,width)]
        groups = np.r_[frac_groups,group_ids[keep]]
        movable = np.isin(group_ids,groups)
        if width >= n:
            movable[:] = True
        fixed = int_x * ~movable
        rhs = upper-mat@fixed
        limited = mat[:,movable].tocsr()
        constrained = np.diff(limited.indptr)>0
        if np.any(rhs[~constrained] < -.00001):
            continue
        warm = None
        if not np.any(fixed):
            warm = best[movable]
        elif np.all(mat @ int_x <= upper+.00001):
            warm = int_x[movable]
        part = native_mip(limited[constrained,:],lower[constrained],rhs[constrained],cost[movable],
                          np.zeros(movable.sum()),np.ones(movable.sum()),warm,min(available,seconds))
        if part is None:
            log('exchange integer repair: no feasible selection with',int(movable.sum()),'columns')
            continue
        fixed[movable] = part
        gain = float(cost @ fixed)
        if gain < float(cost @ best):
            best = fixed
        log('exchange integer gain',int(-gain),'columns',int(movable.sum()))
        if gain <= res.fun*.985 or (gain < -5 and width>=2500):
            break
    if not np.any(best):
        return new_prices
    original_cost = plan.cost
    for col in np.flatnonzero(best):
        keys,replacement = outputs[col]
        for key in keys:
            plan.remove(key)
        for route in replacement:
            plan.add(route)
    assert plan.cost <= original_cost and np.all(plan.fleet <= inst.fleet)
    assert np.all(plan.hosps >= inst.beds) and np.all(plan.subset_covered >= plan.subset_supply)
    return new_prices


def exchange_pass(plan,factory,gp,env,owner,prices,rng,height,width,roff,coff,seconds,maxlen,generation_end,attempts):
    inst = plan.inst
    locs = windows(inst,height,width,roff,coff)
    order = rng.permutation(len(locs))
    records = []
    outputs = []
    for step,j in enumerate(order):
        if time.monotonic() >= generation_end or remaining() < 100:
            break
        cells = locs[j]
        keys = plan.intersect(cells)
        old_aid,old_h,old_fleet,old_cost = window_summary(plan,cells,keys)
        cell_dem = plan.subset_demand[:,cells]
        fixed_aid = plan.aid[list(cells)]-old_aid
        old_cov = np.minimum(cell_dem, fixed_aid+old_aid).sum(axis=1)
        best = {}
        for attempt in range(attempts):
            perturb = prices.copy()
            if attempt:
                perturb[-4] *= rng.uniform(.65,1.45)
                perturb[:inst.nh] *= rng.uniform(.72,1.38)
                perturb[-3:] += rng.uniform(-9,9,size=3)
            proposed = local_window(plan,factory,gp,env,cells,keys,owner,seconds,maxlen,4,perturb)
            if proposed is False:
                continue
            replacement,new_aid,new_h,new_fleet,new_cost = proposed
            cov = np.minimum(cell_dem, fixed_aid+new_aid).sum(axis=1)
            aid_delta = old_cov-cov
            st = tuple(sorted(set(old_h)|set(new_h)))
            pt_delta = tuple(old_h.get(k,0)-new_h.get(k,0) for k in st)
            fleet_delta = new_fleet-old_fleet
            co = new_cost-old_cost
            signature = (tuple((h,p) for h,p in zip(st,pt_delta) if p),tuple(aid_delta),tuple(fleet_delta))
            if co >= 0 and np.all(aid_delta >= 0) and all(p>=0 for p in pt_delta) and np.all(fleet_delta>=0):
                continue
            key = signature
            if key not in best or co < best[key][2]:
                indices = st+tuple(range(inst.nh,inst.nh+10))
                vals = pt_delta+tuple(aid_delta)+tuple(fleet_delta)
                best[key] = (indices,vals,co,replacement)
        if best:
            data = []
            choices = []
            for idx, vals, co,replacement in best.values():
                data.append((idx,vals,co))
                choices.append(len(outputs))
                outputs.append((keys,replacement))
            records.append((choices,data))
        if (step+1) % 2000 == 0:
            log('exchange pricing',step+1,'/',len(locs),'options',len(outputs))
    if not records or remaining() < 28:
        return prices
    return select_exchanges(plan,records,outputs,prices)


def improve(inst,routes,owner,prices,output,score):
    import gurobipy as gp
    plan = Plan(inst,routes)
    factory = PathFactory(inst)
    rng = np.random.default_rng(928)
    if np.any(plan.subset_covered < plan.subset_supply):
        return
    prices = np.maximum(0., -prices)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.setParam('Threads',1)
        env.start()
        for stage,(height,width,roff,coff,seconds,maxlen,radius) in enumerate([
                (2,2,0,0,.021,4,3), (2,4,0,0,.037,7,4), (4,2,0,0,.041,7,4),
                (3,3,1,1,.055,7,4), (2,4,1,2,.055,7,4), (4,2,2,1,.055,7,4),
                (4,4,2,2,.085,6,5), (3,4,0,1,.090,7,5), (4,3,1,0,.090,7,5),
                (4,4,0,0,.100,6,5), (4,4,1,1,.100,6,5), (4,4,3,3,.100,6,5)]):
            if remaining() < 25:
                break
            locs = windows(inst,height,width,roff,coff)
            order = rng.permutation(len(locs))
            nchange=0
            prev = plan.cost
            for step, i in enumerate(order):
                if remaining() < 16:
                    break
                cells = locs[i]
                keys = plan.intersect(cells)
                if len(keys) > 0:
                    nchange += local_window(plan,factory,gp,env,cells,keys,owner,seconds,maxlen,radius)
                if (step+1) % 1500 == 0:
                    log('local pass',stage+1,step+1,'/',len(locs), 'objective',plan.cost,'improvements',nchange)
                    if score > plan.cost:
                        score = export(inst,list(plan.routes.values()),output)
            log('finished local pass',stage+1,'objective',plan.cost,'gain',prev-plan.cost,'changes',nchange)
            if score > plan.cost:
                score = export(inst,list(plan.routes.values()),output)
            if stage in (0, 2, 4, 7) and remaining() > 230:
                amount = min(400, max(65, (remaining()-95)*(.40 if stage == 0 else .32)))
                eh, ew, er, ec = ((2,2,0,0) if stage == 0 else (2,4,(stage//2)%2,0))
                if stage >= 4:
                    eh, ew, er, ec = (4,3,stage%3,stage%2)
                prices = exchange_pass(plan,factory,gp,env,owner,prices,rng,eh,ew,er,ec,
                                       .017 if stage == 0 else .040, 4 if stage == 0 else 7,
                                       time.monotonic()+amount,2 if amount > 195 else 1)
                if score > plan.cost:
                    score = export(inst,list(plan.routes.values()),output)


def main():
    import warnings
    warnings.filterwarnings('ignore', message='Unrecognized options detected')
    inst = Instance(sys.argv[1])
    inst.distances()
    routes, owner, prices = create_initial(inst)
    score = export(inst, routes, sys.argv[2])
    if remaining() > 25:
        try:
            improve(inst, routes, owner, prices, sys.argv[2], score)
        except Exception:
            import traceback
            log('Optional search interrupted; keeping last verified incumbent.')
            traceback.print_exc()


if __name__ == '__main__':
    main()
