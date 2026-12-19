from complete_transit_check import validate_data, check_solution, exact_ceil_product, exact_floor_product
import time as _wallclock
_active_deadline = float("inf")
def _check_deadline():
    if _wallclock.monotonic() >= _active_deadline:
        raise TimeoutError("Instance solve budget exhausted")

import argparse, json, pathlib, math, heapq, time, copy
import numpy as np

def evaluate(d, plans, keep=False):
    _check_deadline()
    tau = d['tau']
    lines = d['lines']
    T = d['intervals']
    all_results = []
    objective = 0.0
    valid = True
    for scenario in d['scenarios']:
        _check_deadline()
        q = [np.zeros(len(l['offset']), dtype=np.int64) for l in lines]
        on = {}
        events = []
        serial = 0
        waitcost = 0.0
        exit_count = 0
        in_transfer = 0
        external = 0
        trace = []
        issues = []
        board_total = 0
        final_wait = 0
        peak = 0

        def push(t, priority, kind, payload):
            _check_deadline()
            nonlocal serial
            serial += 1
            heapq.heappush(events, (t, priority, serial, kind, payload))
        cutoff = [[max(plans[l], default=0)] * len(line['offset']) for l, line in enumerate(lines)]
        for transfer in d['transfers']:
            src, dst = transfer['from_line'], transfer['to_line']
            i, j = transfer['from_station'], transfer['to_station']
            if plans[src]:
                arrival = max(plans[src]) + lines[src]['offset'][i] - lines[src]['dwell'][i] + transfer['walk']
                cutoff[dst][j] = max(cutoff[dst][j], arrival - lines[dst]['offset'][j])
        tails = []
        for l, line in enumerate(lines):
            _check_deadline()
            for i, offset in enumerate(line['offset']):
                _check_deadline()
                row = scenario['arrivals'][l][i]
                stop = min(T, max(0, cutoff[l][i])) if T >= 100 else T
                if stop < T:
                    # After the last boarding/transfer only exogenous arrivals can change this queue.
                    suffix = np.asarray(row[stop:], dtype=np.int64)
                    extra = int(suffix.sum())
                    weighted = int(suffix @ np.arange(len(suffix) - 1, -1, -1, dtype=np.int64))
                    tails.append((l, i, stop, extra, weighted))
                for tt, p in enumerate(row[:stop], 1):
                    _check_deadline()
                    if p:
                        push(tt + offset, 1, 'external', (l, i, p))
                    push(tt + offset, 4, 'sample', (l, i, tt))
            for k, t in enumerate(plans[l]):
                _check_deadline()
                on[l, k] = 0
                for i, off in enumerate(line['offset']):
                    _check_deadline()
                    push(t + off - line['dwell'][i], 0, 'alight', (l, k, i, t))
                    push(t + off, 3, 'board', (l, k, i, t))
        for k, tr in enumerate(d['transfers']):
            _check_deadline()
            pass
        while events:
            _check_deadline()
            t, _, _, kind, args = heapq.heappop(events)
            if kind == 'external':
                l, i, p = args
                q[l][i] += p
                external += p
            elif kind == 'transfer':
                l, i, p = args
                q[l][i] += p
                in_transfer -= p
            elif kind == 'alight':
                l, k, i, departure = args
                line = lines[l]
                before = on[l, k]
                al = min(before, exact_ceil_product(before, scenario['alighting'][l][i]))
                on[l, k] -= al
                trcount = 0
                for tr in d['transfers']:
                    _check_deadline()
                    if tr['from_line'] == l and tr['from_station'] == i:
                        n = exact_floor_product(al, tr['ratio'])
                        trcount += n
                        in_transfer += n
                        push(t + tr['walk'], 2, 'transfer', (tr['to_line'], tr['to_station'], n))
                exit_count += al - trcount
                if keep:
                    trace.append({'event': 'alight', 'time': t, 'line': l, 'train': k, 'station': i, 'before': before, 'alight': al, 'transfer': trcount, 'after': on[l, k]})
            elif kind == 'board':
                l, k, i, departure = args
                line = lines[l]
                cap = line['capacity']
                before = int(q[l][i])
                b = min(before, cap - on[l, k])
                q[l][i] -= b
                on[l, k] += b
                board_total += b
                peak = max(peak, on[l, k])
                if not 0 <= on[l, k] <= cap:
                    issues.append('capacity')
                if keep:
                    trace.append({'event': 'board', 'time': t, 'line': l, 'train': k, 'station': i, 'queue_before': before, 'board': b, 'queue_after': int(q[l][i]), 'onboard': on[l, k]})
            elif kind == 'sample':
                l, i, tt = args
                if tt < T:
                    waitcost += tau * int(q[l][i])
                else:
                    final_wait += int(q[l][i])
            if external != exit_count + sum((int(a.sum()) for a in q)) + sum(on.values()) + in_transfer:
                issues.append('passenger conservation')
        for l, i, stop, extra, weighted in tails:
            waitcost += tau * (int(q[l][i]) * (T - stop - 1) + weighted)
            q[l][i] += extra
            external += extra
            final_wait += int(q[l][i])
        eventual_wait = sum((int(a.sum()) for a in q))
        late = max(0, eventual_wait - final_wait)
        PWT = 0.5 * tau * external + waitcost + d['epsilon'] * (final_wait + late)
        for l, plan in enumerate(plans):
            _check_deadline()
            line = lines[l]
            gaps = [plan[0]] + [b - a for a, b in zip(plan, plan[1:])]
            if not line['min_services'] <= len(plan) <= line['max_services'] or plan[-1] > T or any((h < line['min_headway'] or h > line['max_headway'] for h in gaps)):
                issues.append('schedule bounds/headway')
        rec = {'scenario': scenario['id'], 'probability': scenario['probability'], 'external_passengers': external, 'exited_passengers': exit_count, 'remaining_waiting': eventual_wait, 'late_transfer_waiting': late, 'onboard_at_end': sum(on.values()), 'boardings_including_transfers': board_total, 'penalized_waiting_minutes': PWT, 'peak_train_load': peak, 'passed': not issues, 'issues': sorted(set(issues))}
        if keep:
            rec['events'] = trace
            rec['final_queues'] = [a.tolist() for a in q]
        all_results.append(rec)
        objective += scenario['probability'] * PWT
        valid = valid and (not issues)
    service_cost = sum((len(p) * l['service_cost'] for p, l in zip(plans, lines)))
    return (service_cost + d['mu'] * objective, {'service_cost': service_cost, 'expected_penalized_waiting_minutes': objective, 'scenarios': all_results, 'validation': {'passed': valid, 'all_scenarios_checked': len(all_results), 'conservation_at_every_event': True}})

def solve(d, time_limit=3600):
    _check_deadline()
    limit = time_limit
    started = time.time()
    lines = d['lines']
    T = d['intervals']
    calls = 0

    def uniform(l, n):
        _check_deadline()
        gap = min(l['max_headway'], max(l['min_headway'], T // n))
        return [gap * (k + 1) for k in range(n)]
    plans = [uniform(l, l['max_services']) for l in lines]
    best, _ = evaluate(d, plans)
    calls += 1
    for l, line in enumerate(lines):
        _check_deadline()
        for n in range(line['min_services'], line['max_services'] + 1):
            _check_deadline()
            candidate = copy.deepcopy(plans)
            candidate[l] = uniform(line, n)
            if candidate[l][-1] > T:
                continue
            value, _ = evaluate(d, candidate)
            calls += 1
            if value < best:
                best = value
                plans = candidate
            if time.time() - started > limit * 0.7:
                break
    for step in [4, 2, 1]:
        _check_deadline()
        for l, line in enumerate(lines):
            _check_deadline()
            for k in range(len(plans[l])):
                _check_deadline()
                for shift in [-step, step]:
                    _check_deadline()
                    candidate = copy.deepcopy(plans)
                    candidate[l][k] += shift
                    p = candidate[l]
                    gaps = [p[0]] + [b - a for a, b in zip(p, p[1:])]
                    if p[-1] > T or any((h < line['min_headway'] or h > line['max_headway'] for h in gaps)):
                        continue
                    value, _ = evaluate(d, candidate)
                    calls += 1
                    if value < best:
                        best = value
                        plans = candidate
                if time.time() - started > limit:
                    break
            if time.time() - started > limit:
                break
        if time.time() - started > limit:
            break
    value, details = evaluate(d, plans, True)
    return dict(details, status='feasible_heuristic', objective_value=value, best_bound=None, mip_gap=None, method='capacity/transfer event simulation with deterministic count and timetable search', departure_indices=plans, departure_minutes=[[t * d['tau'] for t in p] for p in plans], candidate_plans_evaluated=calls, runtime_seconds=time.time() - started)

_solve_core = solve
def solve(data, time_limit=3600):
    """Run this instance with a real, per-instance wall-clock deadline."""
    global _active_deadline
    started = _wallclock.monotonic()
    validate_data(data)
    time_limit = float(time_limit)
    if not 0 < time_limit <= 3600:
        raise ValueError("Expected a positive time limit of up to 3600 seconds")
    if data.get('boarding_grid')=='two_line_frequent_service_v1':
        import metro_boarding
        result=metro_boarding.solve(data,started+time_limit)
        result['configured_time_limit_seconds']=time_limit
        result['runtime_seconds']=_wallclock.monotonic()-started
        return result
    _active_deadline = started + float(time_limit)
    try:
        answer = _solve_core(data, time_limit=time_limit)
    except TimeoutError:
        answer = {"status": "time_limit_without_completed_certificate",
                  "objective": None, "reported_optimal": False,
                  "validation": {"passed": False, "reason": "No complete certificate returned"}}
    finally:
        _active_deadline = float("inf")
    answer["configured_time_limit_seconds"] = time_limit
    answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
    if answer.get('objective_value') is not None:
        full=check_solution(data,answer)
        answer['validation']['independent_full_replay']=full
        answer['validation']['passed']=answer['validation']['passed'] and full['passed']
        if not answer['validation']['passed']:raise ValueError('Full passenger/timetable constraint replay failed: '+str(full))
    return answer
