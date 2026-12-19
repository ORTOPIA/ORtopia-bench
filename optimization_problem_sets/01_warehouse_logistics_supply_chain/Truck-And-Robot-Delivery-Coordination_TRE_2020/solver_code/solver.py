import time as _wallclock
_active_deadline = float("inf")
def _check_deadline():
    if _wallclock.monotonic() >= _active_deadline:
        raise TimeoutError("Instance solve budget exhausted")

"""Feasible full-customer TSP-R construction, original paper Eq(1) and route-first DP.
Returns a feasible upper bound, never claims global optimum for the exponential operation set.
"""
import math, itertools, collections, time

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


def solve(data, time_limit=3600):
    _check_deadline()
    started = time.time()
    V = data['sets']['V']
    P = data['parameters']
    depot = P['v_0']
    C = [v for v in V if v != depot]
    coord = P['coordinates']
    ts = P['t_s']
    drop = P['t_l']
    pick = P['t_u']
    cap = int(P['p'])
    dist = P['distance_matrix_completed']
    tv = lambda a, b: dist[a][b] * 3600 / P['v_truck']
    tr = lambda a, b: dist[a][b] * 3600 / P['v_robot']
    route = [depot]
    left = set(C)
    while left:
        _check_deadline()
        nxt = min(left, key=lambda v: (tv(route[-1], v), v))
        route.append(nxt)
        left.remove(nxt)
    route.append(depot)
    for repeat in range(40):
        _check_deadline()
        improved = False
        for i in range(1, len(route) - 2):
            _check_deadline()
            for j in range(i + 1, len(route) - 1):
                _check_deadline()
                if tv(route[i - 1], route[j]) + tv(route[i], route[j + 1]) + 1e-09 < tv(route[i - 1], route[i]) + tv(route[j], route[j + 1]):
                    route[i:j + 1] = reversed(route[i:j + 1])
                    improved = True
        if not improved:
            break

    def cost(s, e, truck, robot):
        _check_deadline()
        tp = [s] + list(truck) + [e]
        rp = [s] + list(robot) + [e]
        tc = sum((tv(a, b) for a, b in zip(tp, tp[1:]))) + ts * (len(truck) + int(e != depot))
        rc = sum((tr(a, b) for a, b in zip(rp, rp[1:]))) + len(robot) * ts + drop + pick if robot else 0
        return (max(tc, rc), tc, rc)
    L = len(route)
    dp = [math.inf] * L
    dp[0] = 0
    prev = [None] * L
    for a in range(L - 1):
        _check_deadline()
        for b in range(a + 1, min(L, a + 8)):
            _check_deadline()
            interior = route[a + 1:b]
            s, e = (route[a], route[b])
            c, tc, rc = cost(s, e, interior, [])
            best = (c, interior, [], tc, rc)
            for k in range(1, min(cap, len(interior)) + 1):
                _check_deadline()
                for subset in itertools.combinations(interior, k):
                    _check_deadline()
                    truck = [v for v in interior if v not in subset]
                    if k <= 4:
                        orders = itertools.permutations(subset)
                    else:
                        rr = []
                        todo = set(subset)
                        cur = s
                        while todo:
                            _check_deadline()
                            nxt = min(todo, key=lambda v: tr(cur, v))
                            rr.append(nxt)
                            todo.remove(nxt)
                            cur = nxt
                        orders = [rr]
                    for robot in orders:
                        _check_deadline()
                        c, tc, rc = cost(s, e, truck, robot)
                        if c < best[0]:
                            best = (c, truck, list(robot), tc, rc)
            if dp[a] + best[0] < dp[b]:
                dp[b] = dp[a] + best[0]
                prev[b] = (a, best)
    ops = []
    b = L - 1
    while b:
        _check_deadline()
        a, z = prev[b]
        c, truck, robot, tc, rc = z
        ops.append(dict(start=route[a], end=route[b], truck=truck, robot=robot, cost=c, truck_duration=tc, robot_duration=rc))
        b = a
    ops.reverse()
    served = []
    errors = []
    total = 0
    for k, o in enumerate(ops):
        _check_deadline()
        if o['start'] != (depot if k == 0 else ops[k - 1]['end']):
            errors.append('disconnected')
        if len(o['robot']) > cap:
            errors.append('robot_capacity')
        served.extend(o['truck'])
        served.extend(o['robot'])
        if o['end'] != depot:
            served.append(o['end'])
        c, tc, rc = cost(o['start'], o['end'], o['truck'], o['robot'])
        total += c
        if abs(c - o['cost']) > 1e-08:
            errors.append('operation_objective')
    if collections.Counter(served) != collections.Counter(C):
        errors.append('customer_coverage')
    if ops[-1]['end'] != depot:
        errors.append('return_depot')
    return {'status': 'feasible_not_proven_optimal', 'objective_value': total, 'best_bound': None, 'gap': None, 'operations': ops, 'truck_seed_route': route, 'validation': {'passed': not errors, 'errors': errors, 'customer_count': len(C), 'served_count': len(served), 'objective_error': abs(total - dp[-1]), 'checks': 'independent Eq(1) duration; robot parcel cap; exact all-customer coverage; connected depot-return tour'}, 'method': 'Full original customer set, route-first 2-opt plus local operation dynamic programming; restricted operation search, objective is upper bound only.', 'runtime': time.time() - started}

_solve_core = solve
def solve(data, time_limit=3600):
    """Run this instance with a real, per-instance wall-clock deadline."""
    global _active_deadline
    started = _wallclock.monotonic()
    _active_deadline = started + 3600
    try:
        answer = _solve_core(data, time_limit=3600)
        if answer.get('operations'):
            answer['validation']=_validation.check_solution(data,answer)
            if not answer['validation']['passed']:answer['status']='validation_failed' 
    except TimeoutError:
        answer = {"status": "time_limit_without_completed_certificate",
                  "objective": None, "reported_optimal": False,
                  "validation": {"passed": False, "reason": "No complete certificate returned"}}
    finally:
        _active_deadline = float("inf")
    answer["configured_time_limit_seconds"] = 3600
    answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
    return answer
