import base64
from dataclasses import dataclass
import io
import json
import os
from pathlib import Path
import sys
import time


def main():
    began = time.monotonic()
    budget = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '300'))
    deadline = began + budget - max(2, min(15, budget * .025))
    def remaining():
        return deadline - time.monotonic()

    for name in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[name] = '1'
    import numpy as np
    from scipy.sparse.csgraph import dijkstra
    import gurobipy as gp
    from gurobipy import GRB

    instance_path, output_path = map(Path, sys.argv[1:3])
    ins = json.loads(instance_path.read_text())
    with np.load(instance_path.parent / ins['data_file'], allow_pickle=False) as data:
        a = dict(data)
    origins, destinations, intermediate = (int(ins[k]) for k in ('origins', 'destinations', 'intermediate'))
    base = origins + destinations
    pairs, classes = a['demand'].shape
    price, shortage, ready, due = (a[k] for k in ('price','shortfall','ready','due'))
    demand = a['demand']
    src = a['od'][:,0]
    dst = origins + a['od'][:,1]
    run, dist, track = (a[k] for k in ('run','distance','track_capacity'))
    handling = 2 * ins['handling']
    unload = 2 * ins['unload_time']
    wait_cost = ins['time_cost']
    coach_cost = ins['coach_cost']
    coach_capacity = ins['coach_capacity']
    open_cost = a['open_cost']
    rate = a['cost_coef'][:,2]
    gain = price + shortage - handling
    fixed_margin = np.stack((np.broadcast_to(gain, demand.shape),
        gain - (a['cost_coef'][:,1]*a['reserved_distance'])[:,None]), axis=1)
    endpoint_cap = a['dwell_capacity'].min(axis=2)
    fixed_limit = np.stack((np.minimum(endpoint_cap[:,0], a['train_cap'][:,0]), endpoint_cap[:,1]), axis=1)
    fixed_ready = a['fixed_time'][:,:,None] - ready
    fixed_arrival = a['fixed_time'] + a['fixed_run']
    fixed_amount = np.clip((due - fixed_arrival[:,:,None])/unload, 0, demand[:,None,:])
    fixed_amount[fixed_ready < 0] = 0
    fixed_amount = np.minimum(fixed_amount, fixed_limit[:,:,None])
    rejection = float(np.sum(demand*shortage))
    rng = np.random.default_rng(715)
    tiny = 1e-9

    @dataclass(frozen=True, slots=True)
    class Route:
        nodes: tuple
        edges: tuple
        length: float
        duration: float
        bottleneck: int

    networks = []
    cache = [{} for _ in range(pairs)]
    for y in range(pairs):
        nodes = np.array([src[y], *range(base, base+intermediate), dst[y]])
        coords = np.ix_(nodes,nodes)
        lens, times, caps = dist[coords], run[coords], track[coords]
        allowed = np.ones(lens.shape,dtype=bool)
        allowed[:,0] = allowed[-1,:] = False
        allowed[0,-1] = False
        np.fill_diagonal(allowed, False)
        networks.append((nodes, lens, times, caps, allowed))

    def get_route(y, nodes):
        nodes = tuple(int(k) for k in nodes)
        routes = cache[y]
        if nodes not in routes:
            tail, head = np.array(nodes[:-1]), np.array(nodes[1:])
            routes[nodes] = Route(nodes, tuple(zip(nodes[:-1],nodes[1:])),
                float(dist[tail,head].sum()), float(run[tail,head].sum()), int(track[tail,head].min()))
        return routes[nodes]

    def shortest(y, qty=0., weight=0., residual=None, penalty=None):
        nodes, lens, times, caps, allowed = networks[y]
        room = caps if residual is None else residual[np.ix_(nodes,nodes)]
        cost = times if weight == np.inf else lens + weight*times
        if penalty is not None:
            cost = cost + penalty[np.ix_(nodes,nodes)]
        mat = np.where(allowed & (room >= qty - 1e-8), cost + tiny, 0.)
        _, predecessor = dijkstra(mat, directed=True, indices=0, return_predecessors=True)
        path = [len(nodes)-1]
        while path[-1] != 0:
            last = int(predecessor[path[-1]])
            if last < 0:
                return None
            path.append(last)
        return get_route(y, nodes[path[::-1]])

    canonical = [shortest(y, weight=np.inf) for y in range(pairs)]
    fastest = np.array([p.duration for p in canonical])
    latest = np.minimum(float(ready.max()), due.min()-fastest)
    shortest_length = np.array([shortest(y).length for y in range(pairs)])
    dep_max_qty = np.minimum(demand, np.maximum(0., (due[None,:]-ready[None,:]-fastest[:,None])/unload))
    assert min(latest) >= 0

    def flow_cost_curve(y):
        nodes, length, _, capacity, allowed = networks[y]
        residual = np.where(allowed, capacity, 0).copy()
        flow = np.zeros_like(residual)
        total, cost = 0, 0.
        curve = []
        upper = int(np.ceil(a['train_cap'][y,1]))
        while total < upper:
            reverse = flow.T > 0
            arc = np.where(reverse, -length.T, length)
            allowed_now = (residual > 0) | reverse
            cost_matrix = np.where(allowed_now, arc, np.inf)
            distance = np.full(len(nodes), np.inf)
            distance[0] = 0.
            pred = np.full(len(nodes), -1)
            column = np.arange(len(nodes))
            for _ in range(len(nodes)-1):
                candidates = cost_matrix + distance[:,None]
                parents = candidates.argmin(axis=0)
                scores = candidates[parents,column]
                change = scores < distance-1e-9
                if not change.any():
                    break
                distance[change] = scores[change]
                pred[change] = parents[change]
            if not np.isfinite(distance[-1]):
                break
            edges = []
            v = len(nodes)-1
            while v != 0:
                u = int(pred[v])
                edges.append((u,v))
                v = u
            amount = min([upper-total] + [flow[v,u] if reverse[u,v] else residual[u,v] for u,v in edges])
            slope = sum(arc[u,v] for u,v in edges)
            curve.append((slope,cost-total*slope))
            cost += slope*amount
            total += amount
            for u,v in edges:
                if reverse[u,v]:
                    flow[v,u] -= amount
                    residual[v,u] += amount
                else:
                    flow[u,v] += amount
                    residual[u,v] -= amount
        return curve

    curves = None

    def value(sol):
        amount, active, coaches, opened, depart, paths = sol
        res = -rejection + (amount[:,:2,:]*fixed_margin).sum() + (amount[:,2,:]*gain).sum()
        res -= wait_cost * ((active[:,:2,:]*fixed_ready).sum() + (active[:,2,:]*(depart[:,None]-ready)).sum())
        res -= coach_cost*coaches.sum() + open_cost@opened
        res -= sum(rate[y]*paths[y][r].length*amount[y,2,r] for y in range(pairs) for r in range(classes))
        return float(res)

    def verify(sol):
        amount, active, coaches, opened, depart, paths = sol
        tol = 2e-7
        assert (amount >= 0).all() and (amount[~active]==0).all()
        assert (amount.sum(1) <= demand+tol).all()
        assert (amount[:,:2,:] <= fixed_amount+tol).all()
        assert (amount[:,:2,:].sum(2) <= fixed_limit+tol).all()
        assert (amount[:,1,:].sum(1) <= coaches*coach_capacity+tol).all()
        assert (amount[:,2,:].sum(1) <= a['train_cap'][:,1]+tol).all()
        assert ((coaches>=1) & (coaches<=3)).all()
        assert (active[:,2,:] <= opened[:,None]).all()
        assert (depart >= 0).all() and ((depart[:,None]-ready)[active[:,2,:]] >= -tol).all()
        station = np.zeros(base)
        np.add.at(station, src, amount.sum((1,2)))
        np.add.at(station, dst, amount.sum((1,2)))
        assert (station <= a['station']+tol).all()
        loads = np.zeros_like(dist)
        for y,row in enumerate(paths):
            for r,p in enumerate(row):
                assert p.nodes[0] == src[y] and p.nodes[-1] == dst[y] and len(p.nodes) >= 3
                assert len(set(p.nodes)) == len(p.nodes) and min(p.nodes[1:-1]) >= base
                assert depart[y]+p.duration+unload*amount[y,2,r] <= due[r]+tol
                for u,v in p.edges:
                    loads[u,v] += amount[y,2,r]
        assert (loads <= track+tol).all()
        return loads

    best = None
    best_value = -float('inf')
    def export(sol):
        nonlocal best, best_value
        objective = value(sol)
        if objective <= best_value+1e-7:
            return False
        verify(sol)
        amount, active, coaches, opened, depart, paths = sol
        arc_list = [(y,r, -1 if u<base else u-base, intermediate if v<base else v-base)
            for y in range(pairs) for r in range(classes) for u,v in paths[y][r].edges]
        od, cargo, tail, head = np.array(arc_list,dtype=np.int64).T
        bio = io.BytesIO()
        np.savez_compressed(bio, amount=amount, active=active, coaches=coaches, open=opened,
            departure=depart, od=od, cargo_class=cargo, tail=tail.astype(np.int32),
            head=head.astype(np.int32), integer_error=np.array([0.]))
        obj = {'npz_base64':base64.b64encode(bio.getvalue()).decode('ascii'), 'objective':objective}
        tmp = output_path.with_name(output_path.name + '.tmp')
        tmp.write_text(json.dumps(obj, separators=(',', ':')))
        tmp.replace(output_path)
        best, best_value = sol, objective
        print('incumbent %.8f at %.2fs' % (objective,time.monotonic()-began), flush=True)
        return True

    empty = np.zeros((pairs,3,classes))
    export((empty, empty.astype(bool), np.ones(pairs,dtype=np.int64), np.zeros(pairs,dtype=bool),
        np.zeros(pairs), [[canonical[y]]*classes for y in range(pairs)]))

    env = gp.Env(empty=True)
    env.setParam('OutputFlag', 0)
    env.setParam('ThreadLimit', 2)
    env.start()
    def optimize(pool, limit, depfix=None, warm=None, relaxed=False, fixed_only=False,
                 freeze_act=None, focus=None):
        if deadline-time.monotonic() < .08:
            return None, float('inf'), None
        with gp.Model(env=env) as m:
            m.Params.Threads = 2
            m.Params.MIPGap = 3e-7
            m.Params.FeasibilityTol = 1e-8
            m.Params.IntFeasTol = 1e-8
            m.Params.Seed = int(rng.integers(100000))
            if freeze_act is not None:
                m.Params.MIPFocus = 1
                m.Params.Heuristics = .15
            m.ModelSense = GRB.MAXIMIZE
            qfix = {}
            zfix = {}
            choices = {}
            y_coach, y_open, y_depart = {}, {}, {}
            arc_items = {}
            station_items = [[] for _ in range(base)]
            objbase = -rejection
            def binary(objective=0., fixed=None):
                return m.addVar(lb=0. if fixed is None else int(fixed), ub=1. if fixed is None else int(fixed),
                    vtype=GRB.BINARY, obj=objective)
            for y in range(pairs):
                local_frozen = freeze_act if focus is None or y not in focus else None
                start, stop = int(src[y]), int(dst[y])
                forced = None if depfix is None else depfix[y]
                dep_lb = 0. if forced is None else float(forced)
                dep_ub = latest[y] if forced is None else float(forced)
                depart = y_depart[y] = m.addVar(lb=dep_lb,ub=dep_ub)
                maxcoach = max(1, min(3, int(np.ceil(fixed_limit[y,1]/coach_capacity))))
                coaches = y_coach[y] = m.addVar(lb=1,ub=maxcoach,vtype=GRB.INTEGER,obj=-coach_cost)
                opened = y_open[y] = binary(-open_cost[y], False if fixed_only else None)
                fixed_quantities = ([], [])
                freight_quantities = []
                if warm is not None:
                    coaches.Start = int(warm[2][y])
                    opened.Start = int(warm[3][y])
                    depart.Start = warm[4][y] if forced is None else forced
                for r in range(classes):
                    cargo_items = []
                    for k in (0,1):
                        cap = fixed_amount[y,k,r]
                        locked = None if local_frozen is None else bool(local_frozen[y,k,r])
                        if cap <= tiny or locked is False:
                            continue
                        key = y,k,r
                        qfix[key] = q = m.addVar(ub=cap, obj=fixed_margin[y,k,r])
                        zfix[key] = z = binary(-wait_cost*fixed_ready[y,k,r], locked)
                        m.addConstr(q <= cap*z)
                        cargo_items.append(q)
                        fixed_quantities[k].append(q)
                        if warm is not None:
                            q.Start = warm[0][y,k,r]
                            z.Start = int(warm[1][y,k,r])
                    if not fixed_only:
                        options = (None,) if relaxed else pool[y][r]
                        if local_frozen is not None and not local_frozen[y,2,r]:
                            options = ()
                        if ready[r] > dep_ub+tiny:
                            options = ()
                        items = []
                        for p in options:
                            cap = min(float(demand[y,r]), p.bottleneck if p is not None else float(track.max()))
                            dur = fastest[y] if p is None else p.duration
                            length = shortest_length[y] if p is None else p.length
                            cap = min(cap,(due[r]-max(dep_lb,ready[r])-dur)/unload)
                            if cap <= tiny or gain[r]-rate[y]*length <= 0.:
                                continue
                            unitval = gain[r]-rate[y]*length
                            q = m.addVar(ub=cap,obj=unitval)
                            z = binary(-wait_cost*(dep_lb-ready[r]) if forced is not None else 0.)
                            m.addConstr(q <= cap*z)
                            items.append((p,q,z,cap,dur))
                            if p is not None:
                                for edge in p.edges:
                                    arc_items.setdefault(edge,{}).setdefault((y,r),[]).append((q,cap))
                            if warm is not None:
                                use = warm[1][y,2,r] and (p is None or p == warm[5][y][r])
                                q.Start = warm[0][y,2,r] if use else 0.
                                z.Start = int(use)
                        if items:
                            choices[y,r] = items
                            use_any = gp.quicksum(item[2] for item in items)
                            q_all = [item[1] for item in items]
                            freight_quantities.extend(q_all)
                            cargo_items.extend(q_all)
                            m.addConstr(use_any <= opened)
                            if local_frozen is not None and len(items) == 1:
                                items[0][2].LB = 1
                            elif local_frozen is not None:
                                m.addConstr(use_any == int(local_frozen[y,2,r]))
                            if forced is None:
                                if ready[r] > dep_lb:
                                    m.addConstr(depart >= dep_lb + (ready[r]-dep_lb)*use_any)
                                upper_wait = dep_ub - ready[r]
                                if upper_wait > tiny:
                                    lower_wait = max(0., dep_lb-ready[r])
                                    wait = m.addVar(ub=upper_wait,obj=-wait_cost)
                                    m.addConstr(wait >= depart-ready[r]-upper_wait*(1-use_any))
                                    if lower_wait > tiny:
                                        m.addConstr(wait >= lower_wait*use_any)
                                    if warm is not None:
                                        wait.Start = max(0.,warm[4][y]-ready[r]) if warm[1][y,2,r] else 0.
                                totaldur = fastest[y]+gp.quicksum((item[4]-fastest[y])*item[2] for item in items)
                                m.addConstr(depart + totaldur + unload*gp.quicksum(q_all) <= due[r])
                        elif local_frozen is not None and local_frozen[y,2,r]:
                            return None, float('inf'), None
                    if cargo_items:
                        m.addConstr(gp.quicksum(cargo_items) <= demand[y,r])
                        station_items[start].extend(cargo_items)
                        station_items[stop].extend(cargo_items)
                for k in (0,1):
                    if fixed_quantities[k]:
                        m.addConstr(gp.quicksum(fixed_quantities[k]) <= fixed_limit[y,k])
                if fixed_quantities[1] and maxcoach > 1:
                    m.addConstr(gp.quicksum(fixed_quantities[1]) <= coaches*coach_capacity)
                elif fixed_quantities[1] and fixed_limit[y,1] > coach_capacity:
                    m.addConstr(gp.quicksum(fixed_quantities[1]) <= coach_capacity)
                if freight_quantities:
                    freight_total = gp.quicksum(freight_quantities)
                    m.addConstr(freight_total <= a['train_cap'][y,1]*opened)
                    if relaxed and curves is not None:
                        excess = m.addVar(obj=-rate[y])
                        for slope, intercept in curves[y]:
                            if slope > shortest_length[y]+1e-7:
                                m.addConstr(excess >= (slope-shortest_length[y])*freight_total + intercept*opened)
            for s,lst in enumerate(station_items):
                if lst:
                    m.addConstr(gp.quicksum(lst) <= a['station'][s])
            for edge, users in arc_items.items():
                if sum(max(cap for q,cap in lst) for lst in users.values()) > track[edge]+tiny:
                    m.addConstr(gp.quicksum(q for lst in users.values() for q,cap in lst) <= track[edge])
            m.ObjCon = objbase
            m.update()
            if m.NumVars > 2000 or m.NumConstrs > 2000:
                print('oversized model',m.NumVars,m.NumConstrs, flush=True)
                return None, float('inf'), None
            m.Params.TimeLimit = max(.025, min(limit, deadline-time.monotonic()-.04))
            m.optimize()
            bound = m.ObjBound
            if m.SolCount == 0:
                return None, bound, None
            amount = np.zeros_like(empty)
            active = np.zeros_like(empty,dtype=bool)
            coaches = np.array([round(y_coach[y].X) for y in range(pairs)],dtype=np.int64)
            opened = np.zeros(pairs,dtype=bool)
            depart = np.zeros(pairs)
            paths = [[canonical[y]]*classes for y in range(pairs)]
            for key, q in qfix.items():
                if q.X > 1e-8 and zfix[key].X >= .5:
                    amount[key] = max(0., q.X-1e-8)
                    active[key] = True
            for (y,r), items in choices.items():
                for p,q,z,cap,dur in items:
                    if q.X > 1e-8 and z.X >= .5:
                        amount[y,2,r] = max(0., q.X-1e-8)
                        active[y,2,r] = opened[y] = True
                        depart[y] = max(depart[y],ready[r])
                        if p is not None:
                            paths[y][r] = p
            return (amount,active,coaches,opened,depart,paths), bound, m.ObjVal

    fixed, _, _ = optimize(None, min(4.,budget*.03), fixed_only=True, warm=best)
    if fixed is not None:
        export(fixed)
    curves = [flow_cost_curve(y) for y in range(pairs)]
    ideal, bound, obj = optimize(None, min(26.,budget*.13), warm=best, relaxed=True)
    if ideal is None:
        ideal = best
    print('routing relaxation incumbent and bound:',obj,bound, flush=True)
    if deadline-time.monotonic() < .2:
        return

    base_routes = [[] for _ in range(pairs)]
    for y in range(pairs):
        paths = {canonical[y]}
        for n in range(base,base+intermediate):
            paths.add(get_route(y,(src[y],n,dst[y])))
        for cap in range(3,int(demand[y].max())+1):
            for w in [0,.65,2.5,8,25,100,np.inf]:
                p = shortest(y, qty=cap, weight=w)
                if p is not None:
                    paths.add(p)
        base_routes[y] = sorted(paths,key=lambda p:(p.length,p.duration,p.nodes))

    def get_pool(target, npaths, flavor=0, incumbent=None):
        load = np.zeros_like(dist) if incumbent is None else verify(incumbent)
        pool = [[[] for r in range(classes)] for y in range(pairs)]
        if incumbent is None:
            incumbent = best
        if flavor % 3 == 0:
            priorities = [(-target[0][y,2,r],rng.random(),y,r) for y in range(pairs) for r in range(classes)]
        else:
            priorities = [(-target[0][y,2,r]*rng.uniform(.75,1.25),rng.random(),y,r) for y in range(pairs) for r in range(classes)]
        greedy_load = np.zeros_like(dist)
        perturb = rng.uniform(0.,2.,size=dist.shape) if flavor%4==3 else 0.
        for _,_, y,r in sorted(priorities):
            want = target[0][y,2,r]
            old = incumbent[0][y,2,r]
            dep = max(ready[r],target[4][y])
            ideal_cap = dep_max_qty[y,r]
            if ideal_cap <= tiny or gain[r]-rate[y]*shortest_length[y]<=0.:
                continue
            desired = min(want if want>tiny else min(float(demand[y,r]),7.),ideal_cap)
            incumbent_p = incumbent[5][y][r]
            selection = pool[y][r]
            if old>tiny:
                selection.append(incumbent_p)
            def add(p):
                if p is not None and p not in selection:
                    selection.append(p)
            def room_on(p, other):
                return min(track[edge]-other[edge] for edge in p.edges)
            def capacity(p, other, departure):
                return max(0., min(demand[y,r],room_on(p,other),(due[r]-departure-p.duration)/unload))
            def choose(paths, other, pref=1.):
                def merit(p):
                    size = min(desired,capacity(p,other,dep))
                    profit = max(0.,gain[r]-rate[y]*p.length)*size
                    share = len(set(p.edges)&set(incumbent_p.edges)) if old>tiny else 0.
                    return profit - pref*sum(other[e]/track[e] for e in p.edges)*.12 - .002*share
                return max(paths,key=merit)
            candidates = set(base_routes[y])
            residual_load = load.copy()
            if old>tiny:
                for e in incumbent_p.edges:
                    residual_load[e] -= old
            residual = track - residual_load
            greedy_residual = track-greedy_load
            congestion = 7.*np.maximum(0., residual_load) / track + perturb
            if want>tiny:
                for masked in (greedy_residual,residual):
                    p = shortest(y, qty=desired, residual=masked)
                    if p is not None:
                        candidates.add(p)
                        if p.duration > due[r]-dep-unload*desired:
                            p = shortest(y, qty=desired, weight=12, residual=masked)
                            if p is not None:
                                candidates.add(p)
                greedy_p = choose(candidates, greedy_load)
                add(greedy_p)
                load_by = min(want,capacity(greedy_p,greedy_load,dep))
                for e in greedy_p.edges:
                    greedy_load[e] += load_by
            add(choose(candidates,residual_load))
            if npaths > len(selection):
                other = np.zeros_like(dist)
                for j in range(npaths-len(selection)+2):
                    if len(selection)>=npaths:
                        break
                    for p in selection[j:] if j==0 else selection[-1:]:
                        for e in p.edges:
                            other[e] += 5 + j*2
                    weight = [0., .6, 3., 12.][(flavor+j)%4]
                    size = desired if j<2 else max(1.,desired-(j-1)*1.3)
                    p = shortest(y, qty=size, weight=weight, penalty=congestion+other)
                    if p is not None:
                        candidates.add(p)
                        add(p)
                if len(selection)<npaths:
                    if flavor%4==2:
                        add(choose(candidates, np.zeros_like(dist)))
                    add(canonical[y])
            pool[y][r] = selection[:npaths]
        return pool

    def route_table(y):
        stops = np.arange(base, base+intermediate)
        left = np.repeat(stops, intermediate)
        right = np.tile(stops, intermediate)
        distinct = left != right
        left, right = left[distinct], right[distinct]
        tails = np.column_stack((np.full(left.size,src[y]),left,right))
        heads = np.column_stack((left,right,np.full(left.size,dst[y])))
        direct_tails = np.column_stack((np.full(stops.size,src[y]),stops,np.full(stops.size,dst[y])))
        direct_heads = np.column_stack((stops,np.full(stops.size,dst[y]),np.full(stops.size,dst[y])))
        tails = np.concatenate((direct_tails,tails))
        heads = np.concatenate((direct_heads,heads))
        return tails, heads, dist[tails,heads].sum(1), run[tails,heads].sum(1)

    route_tables = [route_table(y) for y in range(pairs)]
    neighbors = [[z for z in range(pairs) if z != y and (src[y]==src[z] or dst[y]==dst[z])] for y in range(pairs)]
    archive = [[set() for _ in range(classes)] for _ in range(pairs)]

    def remember(sol):
        for y,r in np.argwhere(sol[1][:,2,:]):
            archive[y][r].add(sol[5][y][r])

    def neighborhood_pool(focus, coupled, targets, trial, fixed_departure, generous=False):
        occupied = verify(best)
        free = occupied.copy()
        for y in focus | coupled:
            for r in np.flatnonzero(best[1][y,2]):
                for edge in best[5][y][r].edges:
                    free[edge] -= best[0][y,2,r]
        residual = track - free
        pool = [[[best[5][y][r]] if best[1][y,2,r] else [] for r in range(classes)] for y in range(pairs)]
        for y in sorted(focus | coupled):
            primary = y in focus
            if primary:
                route_count = (29 if generous else 19) if len(focus)==1 else (17 if generous else 13)
            else:
                route_count = 4
            tails, heads, lengths, times = route_tables[y]
            leftover = residual[tails,heads].min(axis=1)
            oldloads = occupied[tails,heads]-free[tails,heads]
            utilization = np.minimum(1., oldloads/np.maximum(1., residual[tails,heads])).sum(axis=1)
            longpaths = set(p for p in base_routes[y] if len(p.nodes) > 4)
            if primary:
                for quantity in range(2,int(demand[y].max())+1):
                    penalty = np.zeros_like(dist)
                    for step in range(6 if generous else 4):
                        path = shortest(y, qty=quantity, weight=(0.,0.,1.5,.5,3.,.2)[(step+trial)%6],
                                        residual=residual, penalty=penalty)
                        if path is None:
                            break
                        if len(path.nodes)>4:
                            longpaths.add(path)
                        for edge in path.edges:
                            penalty[edge] += 3. + step*.7
            noise = rng.uniform(0., .55 if generous else .22, len(lengths))
            for r in range(classes):
                options = pool[y][r]
                forced = fixed_departure[y]
                if ready[r] > (latest[y] if forced is None else forced)+tiny:
                    continue
                old = best[0][y,2,r]
                target = targets[0][y,2,r]
                if not primary and not best[1][y,2,r] and target <= tiny:
                    continue
                anchor = max(ready[r], best[4][y] if forced is None else forced)
                min_dep = ready[r] if forced is None else forced
                maximum = float(demand[y,r])
                margin = gain[r]-rate[y]*lengths
                amount_cap = np.minimum(np.minimum(maximum,leftover), (due[r]-min_dep-times)/unload)
                viable = (amount_cap > 1e-7) & (margin > 0.)
                if not viable.any():
                    continue
                amount_anchor = np.minimum(amount_cap,(due[r]-anchor-times)/unload)
                amount_anchor = np.maximum(.82*amount_cap,np.maximum(0.,amount_anchor)) if forced is None else amount_cap
                ideal_qty = old if old>tiny else target if target>tiny else maximum
                desired_qty = target if target>tiny else ideal_qty
                qlevels = (ideal_qty, desired_qty, maximum, max(1., maximum-1),
                           max(1., maximum-2), max(1., ideal_qty-1.5), max(1.,maximum*.45),
                           max(1., maximum-3), max(1., maximum*.65))
                congestion = utilization.copy()
                if old > tiny:
                    for edge in best[5][y][r].edges:
                        idx = np.any((tails==edge[0]) & (heads==edge[1]),axis=1)
                        congestion[idx] -= old/max(1.,residual[edge])
                overlap = np.zeros(len(lengths))
                selected = set(options)

                def append(path):
                    if path not in selected:
                        options.append(path)
                        selected.add(path)
                    for edge in path.edges:
                        overlap[np.any((tails==edge[0]) & (heads==edge[1]),axis=1)] += 1.

                for path in options[:]:
                    append(path)
                extra = sorted(archive[y][r] | longpaths, key=lambda p: p.nodes)
                extra_stats = []
                for path in extra:
                    if path in selected:
                        continue
                    cap = min(maximum, *(residual[e] for e in path.edges),
                              (due[r]-min_dep-path.duration)/unload)
                    unit_gain = gain[r]-rate[y]*path.length
                    if cap > tiny and unit_gain>0.:
                        if forced is None:
                            cap = max(.82*cap,min(cap,(due[r]-anchor-path.duration)/unload))
                        load_pen = sum(max(0.,occupied[e]-free[e]-(old if e in best[5][y][r].edges else 0.))/max(1.,residual[e]) for e in path.edges)
                        extra_stats.append((path,cap,unit_gain,load_pen))
                tried = np.zeros(len(lengths),dtype=bool)
                if options:
                    incumbent_nodes = options[0].nodes
                    if len(incumbent_nodes) in (3,4):
                        same = np.ones(len(lengths),dtype=bool)
                        for u,v in options[0].edges:
                            same &= np.any((tails==u) & (heads==v),axis=1)
                        tried |= same & ((np.arange(len(lengths)) < intermediate)==(len(incumbent_nodes)==3))
                for step in range(route_count*2):
                    if len(options) >= route_count:
                        break
                    qty = qlevels[(step + (trial % 4 if step >= 2 else 0))%len(qlevels)]
                    cong_weight = (.03,.17,1.2,.35,.7)[(step//2+trial)%5]
                    overlap_weight = (.12,.39,.86,.23)[(step+trial)%4]
                    merit = np.minimum(qty,amount_anchor)*margin - cong_weight*congestion - overlap_weight*overlap - noise
                    merit[~viable | tried] = -np.inf
                    which = int(merit.argmax())
                    top = float(merit[which])
                    if extra_stats:
                        def score(spec):
                            path,cap,unit_gain,load_pen = spec
                            clash = sum(sum(edge in prev.edges for edge in path.edges) for prev in options)
                            return min(qty,cap)*unit_gain - cong_weight*load_pen - overlap_weight*clash
                        expath = max(extra_stats, key=score)
                        if score(expath)>top:
                            append(expath[0])
                            extra_stats.remove(expath)
                            continue
                    if not np.isfinite(top):
                        break
                    tried[which] = True
                    path = get_route(y, (*tails[which, :2], int(dst[y]))) if which < intermediate else get_route(y,(*tails[which], int(dst[y])))
                    append(path)
                    if len(options)>2 and remaining()<1.:
                        return pool
        return pool

    first_pool = get_pool(ideal,3,0)
    first, _, _ = optimize(first_pool, min(12,budget*.18), depfix=ideal[4], warm=best)
    if first is not None:
        export(first)
        remember(first)
    iteration = 0
    stale = 0
    recent = np.zeros(pairs)
    attempts = np.zeros(pairs,dtype=int)
    last_gain = np.zeros(pairs)
    orders = [6, 2, 7, 3, 9, 4, 1, 0, 5, 8] if pairs==10 else list(range(pairs))
    while remaining() > .65:
        iteration += 1
        if iteration == 1 or (iteration % 15 == 0 and stale > 3):
            targets = ideal if iteration % 2 else best
            depfix = [max(ideal[4][y],best[4][y]) if not best[3][y] else best[4][y] for y in range(pairs)]
            if iteration==1:
                depfix = None
            pool = get_pool(targets,4 if iteration>1 else 3,iteration,best)
            solution, _, _ = optimize(pool,min(21.,max(2.,budget*.07)),depfix=depfix,warm=best)
        else:
            if iteration <= len(orders)+1:
                primary = orders[iteration-2]
            else:
                priority = .045*(iteration-recent) + np.minimum(2.,last_gain) + rng.uniform(0.,.38,pairs)
                priority -= .18 * (best[0][:,2,:].sum(1) < 1.)
                primary = int(np.argmax(priority))
            recent[primary] = iteration
            last_gain[primary] *= .7
            attempts[primary] += 1
            focus = {primary}
            coupled = set(neighbors[primary])
            if attempts[primary]>1 and (iteration%5==0 or (stale>9 and iteration%3==0)) and coupled:
                other = sorted(coupled)[int(rng.integers(len(coupled)))]
                focus.add(other)
                coupled.remove(other)
                coupled.update(set(neighbors[other])-focus)
            depfix = list(best[4])
            for y in coupled:
                if not best[3][y] and ideal[3][y]:
                    depfix[y] = ideal[4][y]
            if attempts[primary] % 4 != 2 or not best[3][primary]:
                for y in focus:
                    depfix[y] = None
            elif attempts[primary]>2 and rng.random()<.45:
                depfix[primary] = max(0.,float(ready[ready < depfix[primary]].max(initial=0.)))
            generous = remaining() > 30 and (len(focus)==1 and (attempts[primary]%3==0 or stale>6))
            targets = ideal if iteration % 3 else best
            pool = neighborhood_pool(focus,coupled,targets,iteration,depfix,generous=generous)
            limit = min(remaining()-.15, max(2.5,min(10.,budget*.06))+min(7,stale*.35))
            old_value = best_value
            solution, _, _ = optimize(pool,limit,depfix=depfix,warm=best,freeze_act=best[1],focus=focus|coupled)
            if solution is not None:
                last_gain[primary] = max(last_gain[primary], value(solution)-old_value)
        if solution is not None:
            remember(solution)
        if solution is not None and export(solution):
            stale = 0
        else:
            stale += 1
        if best_value >= bound-1e-5:
            break
    print('finished %.8f in %.2fs' % (best_value,time.monotonic()-began), flush=True)


if __name__ == '__main__':
    main()
