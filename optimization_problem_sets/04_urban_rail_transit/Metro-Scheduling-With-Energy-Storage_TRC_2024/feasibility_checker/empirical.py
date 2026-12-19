"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0360-REAL45-R3') != 'P0360-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import numpy as np

def _validate_train_service(data, result, tolerance=1e-06):

    def array(value, shape, label):
        x = np.asarray(value, dtype=float)
        if x.shape != shape or not np.all(np.isfinite(x)):
            raise ValueError(label + ': missing/nonfinite/shape')
        return x

    def eq(a, b, label):
        aa, bb = (np.asarray(a, dtype=float), np.asarray(b, dtype=float))
        if not np.all(np.isfinite(aa)) or not np.all(np.isfinite(bb)) or (not np.all(np.abs(aa - bb) <= tolerance * np.maximum(1, np.maximum(np.abs(aa), np.abs(bb))))):
            raise ValueError(label)

    def ge(a, b, label):
        if not np.all(np.asarray(a) >= np.asarray(b) - tolerance):
            raise ValueError(label)
    S, J = (10, int(data.get('operating_trains', 6)))
    shape = (S, J)
    if J <= 0 or ('operating_trains' in data and J != len(data['initial_arrivals'])):
        raise ValueError('Inconsistent operating timetable length')
    required = ['arrival', 'departure', 'dwell', 'headway', 'onboard', 'boarding', 'alighting', 'waiting_before', 'left_behind', 'traction', 'braking', 'immediate_out', 'immediate_in', 'storage_saved', 'storage_taken', 'storage_before', 'storage_after_charge', 'storage_after_discharge', 'auxiliary', 'dwell_adjustment']
    v = {key: array(result[key], shape, key) for key in required}
    for key in ['run', 'run_adjustment', 'levels']:
        v[key] = array(result[key], (S - 1, J), key)
    fixed = {'capacity': 1200, 'storage_capacity_kwh': 500, 'initial_storage_kwh': 250, 'min_headway': 270, 'min_dwell': 20, 'empty_mass_tonnes': 200, 'passenger_mass_tonnes': 0.075, 'rho1': 0.7, 'rho2_kwh_per_second': 500 / 3600, 'charge_efficiency': 0.9, 'discharge_efficiency': 0.9, 'auxiliary_kw': 50, 'passenger_auxiliary_kw': 0.11, 'door_seconds': 3, 'boarding_seconds_per_passenger': 0.03, 'planned_headway': 300}
    for key, value in fixed.items():
        eq(data[key], value, 'Selected-model parameter ' + key)
    eq(data['weights'], [0.8, 1, 1, 1.5, 10, 0.5], 'Selected-model objective weights')
    rp = array(data['run_plan'], (S - 1, J), 'run_plan')
    lp = array(data['dwell_plan'], shape, 'dwell_plan')
    wr = array(data['run_disturbance'], (S - 1, J), 'run_disturbance')
    wg = array(data['dwell_disturbance'], shape, 'dwell_disturbance')
    plan = array(data['departure_plan'], shape, 'departure_plan')
    rate = array(data['arrival_rates'], shape, 'arrival_rates')
    beta = array(data['alighting_rates'], shape, 'alighting_rates')
    a, d, r, l, h = [v[k] for k in ['arrival', 'departure', 'run', 'dwell', 'headway']]
    x, g = (v['run_adjustment'], v['dwell_adjustment'])
    ge(x, -30, 'Running control lower')
    ge(30, x, 'Running control upper')
    ge(g, -15, 'Dwell control lower')
    ge(15, g, 'Dwell control upper')
    eq(r, rp + x + wr, 'Running definition')
    eq(l, lp + g + wg, 'Dwell definition')
    eq(d, a + l, 'Departure definition')
    eq(a[0], array(data['initial_arrivals'], (J,), 'initial_arrivals'), 'Initial arrival')
    eq(a[1:], d[:-1] + r, 'Train movement')
    eq(h[:, 0], d[:, 0] - array(data['previous_departures'], (S,), 'previous_departures'), 'Initial headway')
    eq(h[:, 1:], d[:, 1:] - d[:, :-1], 'Headway')
    ge(h[:, 0], 0, 'Initial headway nonnegative')
    ge(h[:, 1:], 270, 'Safety headway')
    ge(l, 20, 'Minimum dwell')
    ge(r[4], 300, 'Turnaround lower')
    ge(600, r[4], 'Turnaround upper')
    n, b, q, p, m = [v[k] for k in ['onboard', 'boarding', 'alighting', 'waiting_before', 'left_behind']]
    for key in ['onboard', 'boarding', 'alighting', 'waiting_before', 'left_behind']:
        ge(v[key], 0, 'Passenger domain ' + key)
    ge(1200, n, 'Passenger capacity')
    previous_n = np.vstack((np.zeros((1, J)), n[:-1]))
    previous_m = np.column_stack((np.zeros(S), m[:, :-1]))
    eq(q, beta * previous_n, 'Alighting')
    eq(p, rate * h + previous_m, 'Queue propagation')
    eq(b, np.minimum(p, 1200 - previous_n + q), 'Boarding minimum')
    eq(n, previous_n + b - q, 'Onboard recurrence')
    eq(m, p - b, 'Left-behind recurrence')
    ge(l, 3 + 0.03 * (b + q), 'Passenger service dwell')
    tra = np.zeros(shape)
    brk = np.zeros(shape)
    acc = np.zeros(shape)
    dec = np.zeros(shape)
    for s in range(S - 1):
        table = data['running_levels'][s]
        lower = np.asarray(table['lower_time'], dtype=float)
        if not np.all(np.isfinite(lower)) or not np.all(np.diff(lower) > 0):
            raise ValueError('Running-level breakpoint domain')
        for j in range(J):
            eligible = np.flatnonzero(r[s, j] >= lower)
            if not len(eligible):
                raise ValueError('Running time below covered level')
            level = int(eligible[-1])
            eq(v['levels'][s, j], level, 'Running level selection')
            mass = 200 + 0.075 * n[s, j]
            tra[s, j] = mass * table['traction_kwh_per_tonne'][level]
            brk[s + 1, j] = mass * table['braking_kwh_per_tonne'][level]
            acc[s, j] = table['acceleration_seconds'][level]
            dec[s + 1, j] = table['deceleration_seconds'][level]
    eq(v['traction'], tra, 'Traction table and terminal zero')
    eq(v['braking'], brk, 'Braking table and initial zero')
    z = np.zeros((S, J, J))
    seen = set()
    for row in result['brake_traction_overlaps']:
        if len(row) != 6 or not all((isinstance(e, (int, float)) and math.isfinite(e) for e in row)):
            raise ValueError('Immediate-flow record')
        s, j, t, k, overlap, value = row
        if any((e != int(e) for e in [s, j, t, k])) or not (0 <= s < S and 0 <= j < J and (t == S - 1 - s) and (0 <= k < J)):
            raise ValueError('Immediate-flow indices')
        s, j, t, k = map(int, [s, j, t, k])
        key = (s, j, k)
        if key in seen:
            raise ValueError('Duplicate immediate-flow variable')
        seen.add(key)
        actual = max(0, min(a[s, j], d[t, k] + acc[t, k]) - max(a[s, j] - dec[s, j], d[t, k]))
        eq(overlap, actual, 'Physical braking/traction overlap')
        ge(value, 0, 'Immediate flow nonnegative')
        ge(500 / 3600 * actual, value, 'Overlap transfer capacity')
        z[s, j, k] = value
    if 'operating_trains' in data:
        for s in range(S):
            t = S - 1 - s
            overlap = np.maximum(0, np.minimum(a[s, :, None], (d[t] + acc[t])[None, :]) - np.maximum((a[s] - dec[s])[:, None], d[t, None, :]))
            ge(500 / 3600 * overlap, z[s], 'All train pairs meet overlap capacity')
    outgoing = z.sum(axis=2)
    incoming = z[::-1].sum(axis=1)
    eq(v['immediate_out'], outgoing, 'Immediate exported flow sum')
    eq(v['immediate_in'], incoming, 'Immediate imported flow sum')
    ge(0.7 * brk, outgoing, 'Braking availability')
    ge(tra, incoming, 'Traction demand')
    eq(outgoing.sum(), incoming.sum(), 'Immediate conservation')
    for key in ['traction', 'braking', 'immediate_out', 'immediate_in', 'storage_saved', 'storage_taken', 'storage_before', 'storage_after_charge', 'storage_after_discharge', 'auxiliary']:
        ge(v[key], 0, 'Energy domain ' + key)
    before, charged, after, saved, taken = [v[k] for k in ['storage_before', 'storage_after_charge', 'storage_after_discharge', 'storage_saved', 'storage_taken']]
    eq(before[:, 0], 250, 'Initial storage')
    eq(before[:, 1:], after[:, :-1], 'Storage continuity')
    eq(saved, np.minimum(0.9 * np.maximum(0, brk - outgoing / 0.7), 500 - before), 'Saved energy minimum')
    eq(charged, before + saved, 'Storage charging')
    eq(taken, np.minimum(0.9 * charged, np.maximum(0, tra - incoming)), 'Discharge minimum')
    eq(after, charged - taken / 0.9, 'Discharge efficiency')
    for state in [before, charged, after]:
        ge(500, state, 'Storage capacity')
    aux = np.zeros(shape)
    aux[1:] = (50 + 0.11 * n[:-1]) * (a[1:] - a[:-1]) / 3600
    eq(v['auxiliary'], aux, 'Auxiliary energy')
    comp = {'F1_timetable': 0.8 * np.sum((d - plan) ** 2) + np.sum((h[:, 1:] - 300) ** 2), 'F2_waiting': np.sum(0.5 * rate * h * h + 1.5 * previous_m * h), 'F3_energy': 10 * np.sum(tra + aux - incoming - taken), 'F4_control': 0.5 * (np.sum(x * x) + np.sum(g * g))}
    if set(result['objective_components']) != set(comp):
        raise ValueError('Missing objective components')
    for key, value in comp.items():
        eq(result['objective_components'][key], value, key)
    objective = float(sum(comp.values()))
    eq(result['objective_value'], objective, 'Full objective')
    return {'passed': True, 'complete_for_selected_tex': True, 'train_count': J, 'service_stations': S, 'immediate_flow_variables_checked': S * J * J, 'recomputed_objective': objective}

def evaluate(i, d):
    result = _validate_train_service(i, d)
    assert result['passed']
    return result['recomputed_objective']
