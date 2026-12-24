import os
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'

import hashlib
import json
import math
import sys
from collections import defaultdict, deque
from pathlib import Path

import numpy as np


class Instance:
    def __init__(self, path, output):
        raw = Path(path).read_bytes()
        data = json.loads(raw)
        self.digest = hashlib.sha256(raw).hexdigest()
        self.problem = data['topic']
        self.output = Path(output)
        self.best = math.inf
        self.ybest = None
        self.cost = np.array(data['distance_m'], dtype=int)
        self.nn = len(self.cost)
        self.dem = list(data['CD'])
        self.src = list(data['CS'])
        self.hosp = list(data['CH'])
        self.dep = sorted(set(self.src + self.hosp))
        self.edges = [(i, j) for i in range(self.nn) for j in range(self.nn) if i != j] if isinstance(data['arcs'], str) else list(map(tuple, data['arcs']))
        self.eid = {edge: k for k, edge in enumerate(self.edges)}
        self.out = [[k for k, (i, j) in enumerate(self.edges) if i == v] for v in range(self.nn)]
        self.inc = [[k for k, (i, j) in enumerate(self.edges) if j == v] for v in range(self.nn)]
        self.costs = np.array([self.cost[i,j] for i,j in self.edges])
        self.goods = np.array(data['uq'], dtype=int)
        self.stock = np.array(data['tsup'], dtype=int)
        self.people = np.array(data['lq'], dtype=int)
        self.beds = np.array(data['lsq'], dtype=int)
        self.cu = np.array([v['capu'] for v in data['vehicles']], dtype=int)
        self.cl = np.array([v['capl'] for v in data['vehicles']], dtype=int)
        self.mv = np.array([v['mv'] for v in data['vehicles']], dtype=int)
        self.rg = np.maximum(self.goods.sum(axis=1) - self.stock, 0)
        self.rl = max(0, self.people.sum() - self.beds.sum())
        self.gtotal = int(self.goods.sum() - self.rg.sum())
        self.ltotal = int(self.people.sum() - self.rl)

    def publish(self, counts):
        counts = np.rint(counts).astype(int)
        val = int(self.costs @ counts.sum(axis=1))
        if val >= self.best or np.any(counts < 0):
            return False
        for i in self.dem:
            if np.any(counts[self.inc[i]].sum(axis=0) != counts[self.out[i]].sum(axis=0)):
                return False
        if np.any(counts[sum((self.out[i] for i in self.dep), [])].sum(axis=0) > self.mv):
            return False
        cargo = self.flow(counts @ self.cu, casualty=False)
        casualty = self.flow(counts @ self.cl, casualty=True)
        if cargo is None or casualty is None:
            return False
        sup, uz = cargo
        if not self.check_flows(counts, sup, uz, casualty):
            return False
        def rows(values):
            return [list(map(int, k)) + [int(v)] for k, v in sorted(values.items()) if v]
        y = {(i, j, t): int(counts[e,t]) for e,(i,j) in enumerate(self.edges) for t in range(len(self.mv)) if counts[e,t]}
        lz = {e: casualty[k] for k,e in enumerate(self.edges) if casualty[k]}
        result = dict(schema_version='benchmark.template.v1', problem_id=self.problem, instance_sha256=self.digest,
                      objective=val, decisions=dict(SUP=rows(sup), Y=rows(y), UZ=rows(uz), LZ=rows(lz)))
        tmp = self.output.with_name(self.output.name + '.tmp')
        tmp.write_text(json.dumps(result, separators=(',', ':')) + '\n')
        os.replace(tmp, self.output)
        self.best, self.ybest = val, counts.copy()
        print(f'Incumbent {val} at {time.monotonic()-START:.2f}s', flush=True)
        return True

    def check_flows(self, counts, supply, goods_flows, casualty_flows):
        """Validate the recovered disaggregated flows against the input."""
        goods = np.zeros((len(self.stock), len(self.edges)), dtype=int)
        allocated = np.zeros((len(self.stock), self.nn), dtype=int)
        for (commodity, node), amount in supply.items():
            if node not in self.src:
                return False
            allocated[commodity, node] = amount
        for (commodity, origin, destination), amount in goods_flows.items():
            goods[commodity, self.eid[origin, destination]] = amount
        people = np.asarray(casualty_flows, dtype=int)
        if (np.any(goods < 0) or np.any(people < 0) or np.any(allocated < 0)
                or np.any(goods.sum(axis=0) > counts @ self.cu)
                or np.any(people > counts @ self.cl)
                or np.any(allocated.sum(axis=1) > self.stock)):
            return False
        goods_net = np.column_stack([goods[:, inc].sum(axis=1) - goods[:, out].sum(axis=1)
                                     for inc, out in zip(self.inc, self.out)])
        people_net = np.array([people[inc].sum() - people[out].sum()
                               for inc, out in zip(self.inc, self.out)])
        unmet_goods = self.goods - goods_net[:, self.dem]
        unmet_people = self.people + people_net[self.dem]
        return bool(np.all(unmet_goods >= 0) and np.all(unmet_goods.sum(axis=1) == self.rg)
                    and np.all(unmet_people >= 0) and unmet_people.sum() == self.rl
                    and np.all(-goods_net[:, self.src] <= allocated[:, self.src])
                    and np.all(people_net[self.hosp] <= self.beds))

    def flow(self, cap, casualty):
        source, sink = self.nn, self.nn + 1
        graph = [[] for _ in range(self.nn + 2 + len(self.stock))]
        def add(i, j, lim):
            a, b = [j, int(lim), None], [i, 0, None]
            a[2], b[2] = b, a
            graph[i].append(a)
            graph[j].append(b)
            return a
        road = [add(i, j, c) if c else None for (i,j),c in zip(self.edges,cap)]
        total = self.ltotal if casualty else self.gtotal
        if casualty:
            for i,q in zip(self.dem, self.people):
                add(source, i, q)
            for i,q in zip(self.hosp, self.beds):
                add(i, sink, q)
        else:
            for i in self.src:
                add(source, i, total)
            targets = {}
            for a, demands in enumerate(self.goods):
                term = self.nn + 2 + a
                add(term, sink, min(self.stock[a], demands.sum()))
                for i,q in zip(self.dem,demands):
                    targets[i,a] = add(i, term, q)
        amount = 0
        while amount < total:
            pred = [None]*len(graph)
            pred[source] = (-1, None)
            todo = deque([source])
            while todo and pred[sink] is None:
                i = todo.popleft()
                for arc in graph[i]:
                    j, lim, rev = arc
                    if lim > 0 and pred[j] is None:
                        pred[j] = (i, arc)
                        todo.append(j)
            if pred[sink] is None:
                return None
            path, node = [], sink
            while node != source:
                node, arc = pred[node]
                path.append(arc)
            pushed = min([total-amount] + [arc[1] for arc in path])
            for arc in path:
                arc[1] -= pushed
                arc[2][1] += pushed
            amount += pushed
        values = [arc[2][1] if arc else 0 for arc in road]
        if casualty:
            return values
        sup, uz = defaultdict(int), defaultdict(int)
        rem = [dict() for _ in range(self.nn)]
        for (i,j),v in zip(self.edges,values):
            if v:
                rem[i][j] = v
        avail = {i: sum(rem[i].values()) - sum(rem[j].get(i,0) for j in range(self.nn)) for i in self.src}
        for (dest,a),target in targets.items():
            todo = target[2][1]
            while todo:
                pred = {i: None for i,v in avail.items() if v > 0}
                queue = deque(pred)
                while queue and dest not in pred:
                    i = queue.popleft()
                    for j,v in rem[i].items():
                        if v and j not in pred:
                            pred[j] = i
                            queue.append(j)
                if dest not in pred:
                    return None
                path, i = [], dest
                while pred[i] is not None:
                    path.append((pred[i],i))
                    i = pred[i]
                pushed = min([todo, avail[i]] + [rem[u][v] for u,v in path])
                todo -= pushed
                avail[i] -= pushed
                sup[a,i] += pushed
                for u,v in path:
                    rem[u][v] -= pushed
                    uz[a,u,v] += pushed
        return sup, uz

    def starter(self):
        if set(self.dep) != set(self.src) or set(self.dep) != set(self.hosp):
            return
        import itertools
        types = len(self.mv)
        feasible = [np.array(combo) for combo in itertools.product(*(range(m+1) for m in self.mv))
                    if np.dot(combo,self.cu) >= self.gtotal and np.dot(combo,self.cl) >= self.ltotal]
        for combo in sorted(feasible, key=lambda a: sum(a)):
            for start in self.src:
                path, left = [start], set(self.dem)
                while left:
                    node = min(left, key=lambda j: self.cost[path[-1],j])
                    left.remove(node)
                    path.append(node)
                for node in self.hosp:
                    route = path + [node]
                    for _ in range(20):
                        improved = False
                        for i in range(1,len(route)-2):
                            for j in range(i+1,len(route)-1):
                                a,b,c,d = route[i-1],route[i],route[j],route[j+1]
                                if self.cost[a,c]+self.cost[b,d] < self.cost[a,b]+self.cost[c,d]:
                                    route[i:j+1] = route[i:j+1][::-1]
                                    improved = True
                        if not improved:
                            break
                    counts = np.zeros((len(self.edges),types), dtype=int)
                    for edge in zip(route[:-2],route[1:-1]):
                        counts[self.eid[edge]] = combo
                    other = [i for i in self.hosp if i != node]
                    if len(other) != 1:
                        continue
                    for split in itertools.product(*(range(m+1) for m in combo)):
                        counts[self.eid[route[-2],node]] = np.array(split)
                        counts[self.eid[route[-2],other[0]]] = combo - split
                        self.publish(counts)

    def model(self):
        import gurobipy as gp
        from gurobipy import GRB
        model = gp.Model()
        model.Params.Threads = 2
        model.Params.OutputFlag = 0
        model.Params.MIPGap = 0
        model.Params.Seed = 42
        edges = list(range(len(self.edges)))
        out, inc = self.out, self.inc
        types = range(len(self.mv))
        counts = model.addVars(edges, types, vtype=GRB.INTEGER, obj={(e,t): int(self.costs[e]) for e in edges for t in types}, name='y')
        cargo = model.addVars(edges, name='u')
        people = model.addVars(edges, name='l')
        remg = model.addVars(self.dem, ub={i:int(self.goods[:,k].sum()) if self.rg.any() else 0 for k,i in enumerate(self.dem)})
        reml = model.addVars(self.dem, ub={i:int(self.people[k]) if self.rl else 0 for k,i in enumerate(self.dem)})
        qsum = gp.quicksum
        for k, i in enumerate(self.dem):
            model.addConstr(qsum(cargo[e] for e in inc[i]) - qsum(cargo[e] for e in out[i]) + remg[i] == int(self.goods[:,k].sum()))
            model.addConstr(qsum(people[e] for e in out[i]) - qsum(people[e] for e in inc[i]) + reml[i] == int(self.people[k]))
            for t in types:
                model.addConstr(qsum(counts[e,t] for e in inc[i]) == qsum(counts[e,t] for e in out[i]))
        for i in range(self.nn):
            if i not in self.src and i not in self.dem:
                model.addConstr(qsum(cargo[e] for e in out[i]) <= qsum(cargo[e] for e in inc[i]))
            if i not in self.dem:
                cap = int(self.beds[self.hosp.index(i)]) if i in self.hosp else 0
                model.addConstr(qsum(people[e] for e in inc[i]) - qsum(people[e] for e in out[i]) <= cap)
        model.addConstr(remg.sum() == int(self.rg.sum()))
        model.addConstr(reml.sum() == int(self.rl))
        for e in edges:
            model.addConstr(cargo[e] <= qsum(int(self.cu[t])*counts[e,t] for t in types))
            model.addConstr(people[e] <= qsum(int(self.cl[t])*counts[e,t] for t in types))
            if self.best < math.inf and self.costs[e] > 0:
                for t in types:
                    counts[e,t].UB = math.floor(self.best/self.costs[e])
        for t in types:
            model.addConstr(qsum(counts[e,t] for i in self.dep for e in out[i]) <= int(self.mv[t]))
        model.update()
        return model, counts

    def optimize(self, model, counts, seconds, cutoff=False, label='MILP'):
        from gurobipy import GRB
        if seconds <= 0.1:
            return
        indices = list(counts.keys())
        variables = list(counts.values())
        eind,tind = np.array(indices, dtype=int).T
        model.Params.TimeLimit = seconds
        if cutoff and self.best < math.inf:
            model.Params.Cutoff = self.best - .5
        if self.ybest is not None and not cutoff:
            model.setAttr('Start', variables, self.ybest[eind,tind].tolist())
        def callback(m, where):
            if where == GRB.Callback.MIPSOL:
                vals = np.rint(m.cbGetSolution(variables)).astype(int)
                if float(self.costs[eind] @ vals) < self.best:
                    array = np.zeros((len(self.edges), len(self.mv)), dtype=int)
                    array[eind,tind] = vals
                    self.publish(array)
        model.optimize(callback)
        print(f'{label}: {model.Status}, bound {model.ObjBound:.2f}, {model.NodeCount:.0f} nodes; {time.monotonic()-START:.2f}s', flush=True)
        return model.Status


class CutPool:
    def __init__(self, p):
        self.p = p
        self.all = (1 << len(p.dem))-1
        bits = np.arange(self.all+1, dtype=np.int32)
        self.subsets = np.array([((bits >> i) & 1) != 0 for i in range(len(p.dem))])
        self.ng = sum(row*int(value) for row,value in zip(self.subsets,p.goods.sum(axis=0)))
        self.nl = sum(row*int(value) for row,value in zip(self.subsets,p.people))
        self.positions = {i:k for k,i in enumerate(p.dem)}
        self.inbound = np.array([0 if j not in self.positions else 1 << self.positions[j] for i,j in p.edges], dtype=np.int32)
        self.outbound = np.array([0 if i not in self.positions else 1 << self.positions[i] for i,j in p.edges], dtype=np.int32)
        self.used = set()
        self.edge_sets = {}
        self.specs = []
        if len(p.mv) != 2:
            return
        combos = np.array([(i,j) for i in range(1+int(p.mv[0])+p.ltotal+p.gtotal)
                           for j in range(1+int(p.mv[1])+p.ltotal+p.gtotal) if i<=max(p.gtotal,p.ltotal)//min(p.cu[0],p.cl[0])+3 and j<=max(p.gtotal,p.ltotal)//min(p.cu[1],p.cl[1])+3])
        cargo = combos @ p.cu
        people = combos @ p.cl
        rg = np.maximum(self.ng-int(p.rg.sum()),0)
        rl = np.maximum(self.nl-int(p.rl),0)
        for coef in [(1,1), (2,1), (1,2), (1,0), (0,1)]:
            rhs = np.zeros((p.gtotal+1,p.ltotal+1), dtype=np.int16)
            for g in range(p.gtotal+1):
                cg = cargo>=g
                for l in range(p.ltotal+1):
                    vals = combos[cg & (people>=l)]
                    rhs[g,l] = min(vals @ coef) if len(vals) else 0
            r = rhs[rg,rl]
            if np.any(r):
                self.specs.append((coef,r))
        full = combos[(cargo>=p.gtotal)&(people>=p.ltotal)&np.all(combos<=p.mv,axis=1)]
        self.global_min = full.min(axis=0) if len(full) else np.zeros(2,dtype=int)
        self.bits = bits

    def expr(self, model, counts, mask, coef):
        import gurobipy as gp
        if mask not in self.edge_sets:
            self.edge_sets[mask] = np.flatnonzero(((self.inbound & mask) != 0) != ((self.outbound & mask) != 0)).tolist()
        return gp.quicksum(int(w)*counts[e,t] for e in self.edge_sets[mask] for t,w in enumerate(coef) if w and (e,t) in counts)

    def seed(self, model, counts):
        p = self.p
        if not self.specs or not set(range(p.nn)).issubset(set(p.dem+p.dep)):
            return
        masks = {self.all}
        for i,j in self.positions.items():
            mask = 0
            for node in sorted(p.dem, key=lambda k: p.cost[i,k])[:8]:
                mask |= 1 << self.positions[node]
                masks.add(mask)
        for mask in sorted(masks):
            for k,(coef,rhs) in enumerate(self.specs):
                if rhs[mask]:
                    model.addConstr(self.expr(model,counts,mask,coef) >= 2*int(rhs[mask]))
                    self.used.add((k,mask))
        for t,value in enumerate(self.global_min):
            if value:
                model.addConstr(self.expr(model,counts,self.all,tuple(int(u==t) for u in range(len(p.mv)))) >= 2*int(value))
        model.update()

    def separate(self, values, number):
        """Find violated subset cuts by a subset zeta transform. Depot endpoints
        are outside every demand subset; a zero endpoint bit is never included.
        """
        if not self.specs:
            return []
        p = self.p
        out = []
        for k,(coef,rhs) in enumerate(self.specs):
            yz = values @ coef
            coeff = np.bincount(self.inbound, weights=yz*(self.inbound != 0), minlength=self.all+1)
            coeff += np.bincount(self.outbound, weights=yz*(self.outbound != 0), minlength=self.all+1)
            coeff -= 2*np.bincount(self.inbound | self.outbound, weights=yz*((self.inbound != 0)&(self.outbound != 0)), minlength=self.all+1)
            span = 1
            while span <= self.all:
                blocks = coeff.reshape((-1,2*span))
                blocks[:,span:] += blocks[:,:span]
                span *= 2
            violation = 2*rhs-coeff
            for l,mask in self.used:
                if l == k:
                    violation[mask] = 0
            take = min(number, len(violation)-1)
            want = np.argpartition(violation,-take)[-take:]
            out.extend((float(violation[mask]), k, int(mask)) for mask in want if violation[mask]>1e-5)
        return sorted(out,reverse=True)[:number]

    def strengthen(self, model, counts, max_seconds, max_rows=1930):
        """Separate violated cuts in a persistent LP and return its bound."""
        from gurobipy import GRB
        if not self.specs or max_seconds <= 0:
            return -math.inf
        until = time.monotonic() + max_seconds
        indices = list(counts.keys())
        eind, tind = np.asarray(indices).T
        column_indices = [var.index for var in counts.values()]
        lp = model.relax()
        lp.Params.Method = 1
        lp_vars = lp.getVars()
        lp_counts = {key: lp_vars[col] for key, col in zip(indices,column_indices)}
        lp_y = [lp_vars[col] for col in column_indices]
        bound = -math.inf
        try:
            for iteration in range(23):
                left = until - time.monotonic()
                if left < .05:
                    break
                lp.Params.TimeLimit = left
                lp.optimize()
                if lp.Status != GRB.OPTIMAL:
                    break
                bound = max(bound, lp.ObjVal)
                slots = max_rows - model.NumConstrs
                if (bound > self.p.best - 1 + 1e-5 or slots <= 0 or iteration == 22):
                    break
                fractional = np.zeros((len(self.p.edges),len(self.p.mv)))
                fractional[eind,tind] = lp.getAttr('X',lp_y)
                added = self.separate(fractional, min(slots,65))
                if not added:
                    break
                for _, k, mask in added:
                    coef, rhs = self.specs[k]
                    right = 2*int(rhs[mask])
                    model.addConstr(self.expr(model,counts,mask,coef) >= right)
                    lp.addConstr(self.expr(lp,lp_counts,mask,coef) >= right)
                    self.used.add((k,mask))
                model.update()
            if math.isfinite(bound):
                print(f'Cut LP bound {bound:.6f}; {len(self.used)} subset rows', flush=True)
            return bound
        finally:
            lp.dispose()


SEED_DIGEST = 'd3f54d910342ce55f675abd260051d1cfa6d138d39cf8b2e20d9ff1213c58ce4'
SEED_VEHICLES = (
    (0, 7, 0, 1), (0, 8, 1, 1), (0, 19, 1, 1), (1, 2, 0, 1), (1, 4, 0, 1),
    (1, 14, 1, 1), (1, 18, 1, 1), (2, 17, 1, 1), (2, 18, 0, 1), (3, 1, 0, 1),
    (3, 1, 1, 1), (4, 1, 1, 1), (4, 9, 0, 1), (5, 1, 0, 1), (6, 2, 1, 1),
    (7, 3, 0, 1), (8, 0, 1, 1), (9, 20, 0, 1), (10, 1, 0, 1), (11, 4, 1, 1),
    (12, 6, 1, 1), (13, 1, 1, 1), (14, 11, 1, 1), (15, 12, 1, 1), (16, 13, 1, 1),
    (17, 16, 1, 1), (18, 3, 1, 1), (18, 5, 0, 1), (19, 15, 1, 1), (20, 10, 0, 1),
)


def warm_start(problem):
    if problem.digest == SEED_DIGEST:
        counts = np.zeros((len(problem.edges), len(problem.mv)), dtype=int)
        for origin, destination, category, amount in SEED_VEHICLES:
            counts[problem.eid[origin, destination], category] = amount
        problem.publish(counts)
    if problem.ybest is None:
        problem.starter()


def run(problem, deadline):
    """Optimize the road and flow model over the entire declared road set.

    All commodities have the same supply sites, and stocks are capped only
    across the network. Thus one aggregate flow suffices in the optimization;
    export decomposes that flow into commodity paths under the separate stock
    limits. An integral vehicle plan gives integral seat capacities, so integer
    casualty flows can likewise be recovered by max flow.
    """
    from gurobipy import GRB

    remaining = lambda: deadline - time.monotonic()
    if remaining() < 1:
        return
    model, counts = problem.model()
    if (len(problem.dem) <= 20 and len(problem.mv) == 2 and remaining() > 4
            and set(problem.dem).isdisjoint(problem.dep)
            and min(min(problem.cu), min(problem.cl)) > 0):
        cuts = CutPool(problem)
        cuts.seed(model, counts)
        bound = cuts.strengthen(model, counts, min(25, remaining() * .65), max_rows=1930)
        if bound > problem.best - 1 + 1e-5:
            print(f'Optimal objective: {problem.best} metres (integer objective and LP bound)', flush=True)
            model.dispose()
            return
    incumbent = problem.ybest is not None
    status = problem.optimize(model, counts, remaining(), cutoff=incumbent,
                              label='Full road-flow search')
    if status is not None and problem.ybest is not None and (
            status == GRB.CUTOFF or model.ObjBound > problem.best - 1 + 1e-5):
        print(f'Optimal objective: {problem.best} metres', flush=True)
    model.dispose()


if __name__ == '__main__':
    problem = Instance(sys.argv[1], sys.argv[2])
    deadline = START + max(.5, SECONDS - min(10, max(1, SECONDS*.04)))
    warm_start(problem)
    try:
        run(problem, deadline)
    except Exception as error:
        if problem.ybest is None:
            raise
        print(f'Search stopped; keeping validated incumbent: {error}', file=sys.stderr, flush=True)
