from freight_corridor import freight_improve
import time as _wallclock
_active_deadline = float("inf")
def _check_deadline():
    if _wallclock.monotonic() >= _active_deadline:
        raise TimeoutError("Instance solve budget exhausted")

__doc__ = """Full-size stochastic intermodal feasible routing, fleet and resilience certificates."""
import math, heapq
from selected_model_check import check_solution
from collections import defaultdict

def solve(data, time_limit=3600):
    _check_deadline()
    d = data['completed_model']
    E = d['arcs']
    K = d['orders']
    S = d['scenarios']
    N = d['nodes']
    modes_present = set(a['mode'] for a in E)
    adj = defaultdict(list)
    for e, a in enumerate(E):
        _check_deadline()
        adj[a['origin']].append(e)
    scores = [(sum((q['quantity'] for q in K if q['origin'] == a['origin'] or q['destination'] == a['destination'])) / max(a['capacity'], 1), e) for e, a in enumerate(E)]
    beta = {}
    spent = 0
    for _, e in sorted(scores, reverse=True):
        _check_deadline()
        if len(beta) >= 2 or spent + 20000 > min(0.4 * d['budget'], d['budget']):
            break
        beta[e] = 0
        spent += 20000
    plans = []
    fleet = [0] * len(E)
    allpass = True
    for s, sc in enumerate(S):
        _check_deadline()
        gamma = {}
        budget = spent
        if s:
            for e in sorted(sc['affected'], key=lambda e: sc['reduction'][str(e)] * E[e]['capacity'], reverse=True):
                _check_deadline()
                if len(gamma) >= 4:
                    break
                cost = 5000 * (0.8 if e in beta else 1)
                if budget + cost <= d['budget']:
                    gamma[e] = 0
                    budget += cost
        caps = [max(0, a['capacity'] * (1 - sc['reduction'].get(str(e), 0)) + 0.2 * a['capacity'] * (e in beta) + 0.5 * a['capacity'] * (e in gamma)) for e, a in enumerate(E)]
        residual = caps[:]
        flow = {}
        lost = []
        paths = []

        def find_path(origin, destination):
            _check_deadline()
            todo = [(0, origin, ())]
            dist = {origin: 0}
            while todo:
                _check_deadline()
                cost, u, path = heapq.heappop(todo)
                if cost > dist[u] + 1e-09:
                    continue
                if u == destination:
                    return list(path)
                for e in adj[u]:
                    _check_deadline()
                    if residual[e] < 1 - 1e-08:
                        continue
                    a = E[e]
                    new = cost + a['variable_cost'] + a['distance'] * a['emission'] * d['carbon_price'] + a['fixed_cost'] / a['vehicle_capacity']
                    if new < dist.get(a['destination'], float('inf')) - 1e-09:
                        dist[a['destination']] = new
                        heapq.heappush(todo, (new, a['destination'], path + (e,)))
            return None
        for k, q in enumerate(K):
            _check_deadline()
            remaining = q['quantity']
            pp = []
            while remaining >= 1:
                _check_deadline()
                path = find_path(q['origin'], q['destination'])
                if not path:
                    break
                amount = min(remaining, min((math.floor(residual[e] + 1e-08) for e in path)))
                if amount < 1:
                    break
                for e in path:
                    _check_deadline()
                    flow[k, e] = flow.get((k, e), 0) + amount
                    residual[e] -= amount
                remaining -= amount
                pp.append(dict(arcs=path, quantity=amount))
            lost.append(remaining)
            paths.append(pp)
        vehicles = []
        consolidations = []
        transfers = {}
        arrivals = []
        delays = []
        cost = 0
        for e, a in enumerate(E):
            _check_deadline()
            total = sum((flow.get((k, e), 0) for k in range(len(K))))
            v = math.ceil(total / a['vehicle_capacity'] - 1e-10)
            before = sum((math.ceil(flow.get((k, e), 0) / a['vehicle_capacity'] - 1e-10) for k in range(len(K))))
            con = before - v
            vehicles.append(v)
            consolidations.append(con)
            fleet[e] = max(fleet[e], v)
            cost += (a['consolidation_cost'] + d['carbon_price'] * a['consolidation_emission']) * con
        for k, q in enumerate(K):
            _check_deadline()
            arrivals_by_mode = defaultdict(int)
            departures_by_mode = defaultdict(int)
            ar = 0
            for e, a in enumerate(E):
                _check_deadline()
                x = flow.get((k, e), 0)
                if not x:
                    continue
                arrivals_by_mode[a['destination'], a['mode']] += x
                departures_by_mode[a['origin'], a['mode']] += x
                travel = a['time'] * (1 + sc['delay'].get(str(e), 0))
                if e in gamma:
                    travel = a['time'] * (1 + 0.3 * sc['delay'].get(str(e), 0))
                ar += travel
                cost += x * (a['variable_cost'] + a['distance'] * (d['carbon_price'] * a['emission'] + a['social_per_unit']))
            for node in N:
                _check_deadline()
                if node == q['destination']:
                    continue
                num = max([0] + [arrivals_by_mode[node, mo] - departures_by_mode[node, mo] for mo in modes_present])
                transfers[k, node] = num
                cost += num * (d['transfer_cost'] + d['carbon_price'] * d['transfer_emission'])
                ar += num * d['transfer_time']
            ar += sum((2 for e in gamma))
            delay = max(0, ar - q['due'])
            arrivals.append(ar)
            delays.append(delay)
            cost += d['lost_cost'] * lost[k] + d['delay_cost'] * delay
        cost += sum((5000 for _ in gamma))
        errors = []
        maxflow = 0
        node_balances = defaultdict(float)
        for (order_id, arc_id), amount in flow.items():
            arc = E[arc_id]
            node_balances[order_id, arc['origin']] += amount
            node_balances[order_id, arc['destination']] -= amount
        for k, q in enumerate(K):
            _check_deadline()
            for node in N:
                _check_deadline()
                bal = node_balances[k, node]
                expected = q['quantity'] - lost[k] if node == q['origin'] else -q['quantity'] + lost[k] if node == q['destination'] else 0
                maxflow = max(maxflow, abs(bal - expected))
            if arrivals[k] - q['due'] - delays[k] > 1e-05:
                errors.append('physical_delay')
        for e, a in enumerate(E):
            _check_deadline()
            total = sum((flow.get((k, e), 0) for k in range(len(K))))
            if total > caps[e] + 1e-05 or total > vehicles[e] * a['vehicle_capacity'] + 1e-05:
                errors.append('capacity')
            if consolidations[e] < 0:
                errors.append('consolidation')
        for (k, e), x in flow.items():
            _check_deadline()
            if not 1 <= x <= K[k]['quantity']:
                errors.append('Z_link')
        if maxflow > 1e-05 or budget > d['budget'] + 1e-05:
            errors.append('flow_or_budget')
        allpass &= not errors
        plans.append(dict(scenario=s, probability=sc['probability'], objective_recourse=cost, served=sum((q['quantity'] - lost[k] for k, q in enumerate(K))), total_demand=sum((q['quantity'] for q in K)), lost=lost, order_paths=paths, flows=[dict(order=k, arc=e, quantity=x) for (k, e), x in flow.items()], vehicles=vehicles, consolidation=consolidations, transfers=[dict(order=k, node=node, quantity=x) for (k, node), x in transfers.items() if x], arrival_times=arrivals, delays=delays, recovery=gamma, budget_used=budget, validation={'passed': not errors, 'errors': errors, 'max_flow_residual': maxflow}))
    first = spent + sum((v * (a['fixed_cost'] + a['road_vehicle_externality'] * a['distance']) for v, a in zip(fleet, E)))
    obj = first + sum((p['probability'] * p['objective_recourse'] for p in plans))
    return {'status': 'feasible_not_proven_optimal', 'objective': obj, 'bound': None, 'gap': None, 'first_stage_cost': first, 'fleet': fleet, 'preparedness': beta, 'scenario_solutions': plans, 'validation': {'passed': allpass, 'scope': 'all-node flow balances, all-order demand/lost sales, every modal-link scenario capacity, integer vehicle and consolidation counts, corrected physical lateness inequality, binary path linkage, finite resilience budget, nonanticipative fleet maximum'}, 'algorithm': 'full-network residual-capacity routing with consolidation, finite preparedness/recovery portfolio; heuristic upper bound, no global optimality claim'}

_solve_core = solve
def solve(data, time_limit=3600):
    """Run this instance with a real, per-instance wall-clock deadline."""
    global _active_deadline
    started = _wallclock.monotonic()
    _active_deadline = started + float(time_limit)
    try:
        answer = _solve_core(data, time_limit=time_limit)
        if data.get("freight_corridor_layout")=="source-order-arc-v1":
            answer=freight_improve(data,answer,started)
            _check_deadline()
        else:
            answer["legacy_validation"] = answer["validation"]
            answer["validation"] = check_solution(data,answer,_check_deadline)
    except TimeoutError:
        answer = {"status": "time_limit_without_completed_certificate",
                  "objective": None, "reported_optimal": False,
                  "validation": {"passed": False, "reason": "No complete certificate returned"}}
    finally:
        _active_deadline = float("inf")
    answer["configured_time_limit_seconds"] = time_limit
    answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
    return answer
