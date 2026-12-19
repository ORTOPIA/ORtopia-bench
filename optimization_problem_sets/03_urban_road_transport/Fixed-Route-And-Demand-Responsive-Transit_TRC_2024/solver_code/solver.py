import time as _wallclock
_active_deadline = float("inf")
def _check_deadline():
    if _wallclock.monotonic() >= _active_deadline:
        raise TimeoutError("Instance solve budget exhausted")

"""Source-faithful feasible-plan search, with explicit certificates, not a global proof."""
import math, copy

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

from collections import defaultdict

def evaluate(d, timetable, groups, drt):
    _check_deadline()
    I = len(timetable)
    S = d['stations']
    loads = [[0] * (S - 1) for _ in range(I)]
    assign = []
    dc = defaultdict(int)
    pa = 0
    for p in groups:
        _check_deadline()
        u, v, at, n = (p['origin'], p['destination'], p['arrival'], p['size'])
        options = []
        for i, tr in enumerate(timetable):
            _check_deadline()
            if tr['departure'][u] >= at:
                options.append((tr['departure'][u], 0, i, tr['arrival'][v] - tr['departure'][u]))
        for j, q in enumerate(drt):
            _check_deadline()
            if q['origin'] == u and q['destination'] == v and (q['departure'] >= at):
                options.append((q['departure'], 1, j, q['duration']))
        if not options:
            return None
        dep, mode, j, ride = min(options)
        wait = dep - at
        if sum((1 for o in options if o[0] == dep)) > 1:
            return None
        if mode == 0:
            for z in range(u, v):
                _check_deadline()
                loads[j][z] += n
        else:
            dc[j] += n
        pa += d['value_time'] * (d['wait_weight'] * wait + d['ride_weight'] * ride) * n
        assign.append(dict(passenger=p['id'], mode='FLS' if mode == 0 else 'DRT', service=j, wait=wait, ride=ride))
    forms = [max(1, math.ceil(max(row, default=0) / d['capacity'])) for row in loads]
    if max(forms) > d['max_formation']:
        return None
    ev = defaultdict(lambda: defaultdict(int))
    op = 0
    for i, tr in enumerate(timetable):
        _check_deadline()
        f = forms[i]
        op += (0.55 + 0.35 * f) * d['running_time'] * (S - 1)
        for u in range(1, S - 1):
            _check_deadline()
            ev[u][tr['arrival'][u]] += f
            ev[u][tr['departure'][u]] -= f
    units = []
    for j, q in enumerate(drt):
        _check_deadline()
        f = max(1, math.ceil(dc[j] / d['capacity']))
        units.append(f)
        if f > d['max_formation']:
            return None
        op += (0.55 + 0.35 * f) * q['duration']
        ev[q['origin']][q['departure']] -= f
        ev[q['destination']][q['departure'] + q['duration']] += f
    inventory = []
    for u in range(1, S - 1):
        _check_deadline()
        cur = d['initial_units'][u]
        vals = []
        for t, change in sorted(ev[u].items()):
            _check_deadline()
            cur += change
            vals.append([t, cur])
            if cur < 0 or cur > d['depot_capacity'][u]:
                return None
        inventory.append(dict(station=u, events=vals))
    return dict(objective=d['zeta_pa'] * pa + d['zeta_op'] * op, passenger_cost=pa, operator_cost=op, assignments=assign, formations=forms, loads=loads, drt=[dict(q, formation=units[j], passengers=dc[j]) for j, q in enumerate(drt)], inventory=inventory)

def construct_timetable(d):
    """Construct an all-stop candidate from timetable parameters only."""
    _check_deadline()
    S = d['stations']
    bases = d['baseline_arrivals']
    ids = d['train_order_ids']
    dwells = d['dwells']
    shifts = d['shift_bounds']
    run = d['running_time']
    headway = d['headway']
    if not isinstance(S, int) or isinstance(S, bool) or S < 2:
        raise ValueError('stations must be an integer of at least 2')
    if not bases or not (len(bases) == len(ids) == len(dwells) == len(shifts)):
        raise ValueError('Train parameter arrays must have the same nonzero length')
    def integer(value):
        return isinstance(value, int) and not isinstance(value, bool)
    if not integer(run) or run <= 0 or not integer(headway) or headway < 0:
        raise ValueError('Running time and headway must be valid integer minutes')
    timetable = []
    for i, base in enumerate(bases):
        _check_deadline()
        dwell = dwells[i]
        bounds = shifts[i]
        if (not integer(base) or not integer(dwell) or dwell < 0
                or len(bounds) != 2 or not all(integer(v) for v in bounds)
                or bounds[0] > bounds[1]):
            raise ValueError('Invalid baseline, dwell, or shift bounds for train ' + str(ids[i]))
        departure_offsets = [u * (dwell + run) + dwell for u in range(S)]
        first_arrival = max(1, base + bounds[0])
        if timetable:
            # Different train dwell times can make a downstream headway bind.
            first_arrival = max(first_arrival, max(
                previous + headway - departure_offsets[u]
                for u, previous in enumerate(timetable[-1]['departure'])))
        if first_arrival > base + bounds[1]:
            raise ValueError('No all-stop candidate fits the shift bounds for train ' + str(ids[i]))
        timetable.append(dict(
            id=ids[i],
            arrival=[first_arrival + u * (dwell + run) for u in range(S)],
            departure=[first_arrival + offset for offset in departure_offsets]))
    return timetable


def solve(data, time_limit=3600):
    _check_deadline()
    d = data['completed_model']
    tt = construct_timetable(d)
    solutions = []
    expected = 0
    for s in d['scenarios']:
        _check_deadline()
        current = []
        best = evaluate(d, tt, s['passengers'], current)
        if best is None:
            raise ValueError('Baseline certificate failed; no silent demand reduction')
        for p in sorted(s['passengers'], key=lambda z: z['arrival']):
            _check_deadline()
            dep = p['arrival'] + 1
            candidate = dict(origin=p['origin'], destination=p['destination'], departure=dep, duration=(p['destination'] - p['origin']) * d['running_time'])
            if any((all((q[k] == candidate[k] for k in ['origin', 'destination', 'departure'])) for q in current)):
                continue
            alt = evaluate(d, tt, s['passengers'], current + [candidate])
            if alt and alt['objective'] < best['objective'] - 1e-08:
                current.append(candidate)
                best = alt
        check = evaluate(d, tt, s['passengers'], current)
        errors = []
        for i, tr in enumerate(tt):
            _check_deadline()
            if not d['shift_bounds'][i][0] <= tr['arrival'][0] - d['baseline_arrivals'][i] <= d['shift_bounds'][i][1]:
                errors.append('shift')
            for u in range(d['stations']):
                _check_deadline()
                if tr['departure'][u] - tr['arrival'][u] != d['dwells'][i]:
                    errors.append('dwell')
                if u and tr['arrival'][u] != tr['departure'][u - 1] + d['running_time']:
                    errors.append('run')
                if i and tr['departure'][u] - tt[i - 1]['departure'][u] < d['headway']:
                    errors.append('headway')
        if check is None or abs(check['objective'] - best['objective']) > 1e-06:
            errors.append('full_plan')
        best['validation'] = {'passed': not errors, 'errors': errors, 'all_passenger_groups_covered': len(best['assignments']) == len(s['passengers']), 'scope': 'timetable dynamics and headways; first available service and waiting/ride times; all passenger loads; finite integer formations; intermediate-depot event balances and capacities; weighted objective'}
        best['scenario'] = s['id']
        solutions.append(best)
        expected += s['probability'] * best['objective']
    return {'status': 'feasible_not_proven_optimal', 'objective': expected, 'bound': None, 'gap': None, 'timetable': tt, 'scenario_solutions': solutions, 'validation': {'passed': all((x['validation']['passed'] for x in solutions))}, 'algorithm': 'complete all-stop timetable feasible-plan search with improving DRT insertions; no global optimality claim'}

_solve_core = solve
def solve(data, time_limit=3600):
    """Run this instance with a real, per-instance wall-clock deadline."""
    if data.get('feeder_market_encoding')=='observed_feeder_minutes_v1':
        import observed_feeder_transit,sys
        return observed_feeder_transit.solve(data,sys.modules[__name__],time_limit)
    global _active_deadline
    started = _wallclock.monotonic()
    _active_deadline = started + min(3600,time_limit)
    try:
        answer = _solve_core(data, time_limit=time_limit)
        if data['completed_model'].get('indexed_arrivals') and 'timetable' in answer:
            _validation.add_grid_decisions(data['completed_model'],answer['timetable'])
        if answer.get('timetable'):
            answer['validation']=_validation.check_solution(data,answer)
            if not answer['validation']['passed']:answer['status']='validation_failed'
    except TimeoutError:
        answer = {"status": "time_limit_without_completed_certificate",
                  "objective": None, "reported_optimal": False,
                  "validation": {"passed": False, "reason": "No complete certificate returned"}}
    finally:
        _active_deadline = float("inf")
    answer["configured_time_limit_seconds"] = min(3600,time_limit)
    answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
    return answer
