"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0172-ATLANTA-2012-CLOSED-COHORT') != 'P0172-ATLANTA-2012-CLOSED-COHORT':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0172(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Staffing, budget, service, patient transitions and partition envelopes', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import itertools
import numpy as np

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

def known(c, label):
    if not c:
        raise Unknown(label)

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def integer(x):
    y = number(x)
    require(near(y, round(y), 1e-07), 'integrality')
    return round(y)

def check_clinic(d, s):
    X = ('U', 'W', 'E', 'M', 'D')
    A = ('R', 'Icare', 'ID', 'IM', 'V')
    H = d['H']
    N = np.asarray(d['risk_population'])
    q = np.asarray(d['utility'])
    state = {k: np.asarray(s['states'][k], dtype=float) for k in X}
    act = {k: np.asarray(s['services'][k], dtype=float) for k in A}
    screen = np.asarray(s['screen'])
    staff = np.asarray(s['staff'])
    assert all((a.shape == (H + 1, 2, 14) and np.isfinite(a).all() for a in state.values()))
    assert all((a.shape == (H, 2, 14) and np.isfinite(a).all() for a in act.values()))
    assert screen.shape == (H, 2) and np.isfinite(screen).all() and (staff.shape == (4, 3)) and np.equal(staff, staff.astype(int)).all() and (staff >= 1).all()
    assert np.isfinite(staff).all() and np.all((0 <= screen) & (screen <= 1)) and (d['new_arrivals'] == 0)
    res = {}

    def check(k, v):
        maximum = float(np.max(v))
        res[k] = max(res.get(k, 0), maximum, 0.0)

    def eq(k, a, b):
        check(k, np.abs(np.asarray(a) - b))
    for k, v in state.items():
        check('state_nonnegative', -v)
        check('state_upper_bound', v - N[None, :, None])
        eq('all_initial_states', v[0], d['U_initial'] if k == 'U' else 0)
    for v in act.values():
        check('service_nonnegative', -v)
    for r in range(2):
        un, tr = [np.asarray(d['theta'][str(j + 2 * r)]) for j in (12, 13)]
        for m in [un, tr]:
            assert (m >= 0).all() and abs(m.sum(axis=1) - 1).max() < 1e-14 and (m[-1, -1] == 1) and (not m[-1, :-1].any())
        z = np.asarray(d['on_treatment'])
        for t in range(H):
            u, w, b, m, rxd = [state[k][t, r] for k in X]
            ret, care, idc, imc, vol = [act[k][t, r] for k in A]
            eq('link_treatment', idc, z * care)
            eq('link_monitor', imc, (1 - z) * care)
            U = (u[:7] - vol[:7]) @ un[:7] + ret[0] * un[0]
            W = (w - ret + np.r_[vol[:7], u[7:]]) @ un
            E = (ret[1:] + b[1:] - imc[1:]) @ un[1:] - idc[1:] @ tr[1:]
            Mon = (m[1:] + imc[1:]) @ un[1:] - (m * z)[1:] @ tr[1:]
            D = (rxd + z * m + idc)[1:] @ tr[1:]
            for k, v in zip(X, [U, W, E, Mon, D]):
                eq('transition_' + k, state[k][t + 1, r], v)
            check('sample_queue', ret[:13] - w[:13] - np.r_[vol[:7], u[7:13]])
            eq('no_death_result', ret[13], 0)
            check('care_queue', care[1:13] - b[1:13] - ret[1:13])
            eq('no_ineligible_care', care[[0, 13]], 0)
        for t in range(H + 1):
            eq('mass_conservation', sum((v[t, r].sum() for v in state.values())), N[r])
    costs = []
    workloads = []
    minimum_capacity_slack = float('inf')
    for t in range(H):
        load = [float(act['V'][t, :, :7].sum() + state['U'][t, :, 7:13].sum()), float(act['R'][t, :, :13].sum()), float((state['M'][t, :, :13] * np.asarray(d['eta_M'][:13])).sum() + (state['D'][t, :, :13] * np.asarray(d['eta_D'][:13])).sum())]
        workloads.append(load)
        count = 0
        for k, l in itertools.product(range(4), range(3)):
            y = d['minutes_per_visit'][k][l]
            if y:
                cap = d['resource_minutes'][k][l] * staff[k, l] / y + d['service_log_offset']
                minimum_capacity_slack = min(minimum_capacity_slack, cap - load[l])
                check('capacity', load[l] - cap)
                count += 1
        assert count == 6
    for y in range(H // 12):
        ts = slice(12 * y, 12 * (y + 1))
        test = d['material_cost'] * sum((v[0] for v in workloads[ts]))
        pay = 12 * sum((w * sum(v) for w, v in zip(d['monthly_wage'], staff)))
        clinic = sum((float((state[k][ts, :, :13] * np.asarray(d['state_cost'])[:13, i]).sum()) for i, k in enumerate(X)))
        costs.append(float(test + pay + clinic))
        check('budget', test + pay + clinic - d['budget'][y])
    objective = sum((float((state[k][:-1] * q).sum()) for k in X))
    return (objective, res)

def check_P0172(x, d):
    import numpy as np
    H = x['H']
    N = np.array(x['risk_population'])
    G = x['gamma']
    K = x['big_M']
    m = x['partitions']
    flip = 'U[0,1,0]' in d
    selected = {}
    for name, v in d.items():
        if name.startswith('partition['):
            idx, choice = name[10:-1].rsplit(',', 1)
            n = int(choice)
            require(name.endswith(']') and 1 <= n <= m and (choice == str(n)) and (v in (0, 1)), 'partition domain')
            if v:
                require(idx not in selected, 'multiple selected partitions')
                selected[idx] = n
    require(len(selected) == H * 2 * 14, 'one partition for every cohort and period')

    def get(a, t, r, i):
        idx = f'{r},{t + 1},{i}' if flip else f'{r},{i},{t + 1}'
        return selected[idx] if a == 'partition' else number(d[a + '[' + idx + ']'])

    def arr(a):
        return np.array([[[get(a, t, r, i) for i in range(14)] for r in range(2)] for t in range(H + int(a in ('U', 'W', 'E', 'M', 'D')))])
    state = {k: arr(k) for k in ('U', 'W', 'E', 'M', 'D')}
    act = {k: arr(k if k != 'Icare' else 'care') for k in ('R', 'Icare', 'ID', 'IM', 'V')}
    screen = np.array([[number(d[f'screen[{r},{t + 1}]']) for r in range(2)] for t in range(H)])
    staff = [[integer(d[f'staff[{j},{k}]']) for k in x['locations']] for j in ['phys', 'nurse', 'lab', 'couns']]
    obj, res = check_clinic(x, dict(states=state, services=act, screen=screen, staff=staff))
    require(max(res.values()) < 2e-06, f'patient replay {max(res, key=res.get)} {max(res.values()):g}')
    part = arr('partition')
    U = state['U'][:-1]
    V = act['V']
    s = screen[:, :, None]
    lo = (part - 1) * N[None, :, None] / m
    hi = part * N[None, :, None] / m
    require(np.all((lo - 2e-06 <= U) & (U <= hi + 2e-06)), 'partition bounds')
    require(np.all((V >= np.maximum(G * lo * s, G * U + G * hi * (s - 1)) - 2e-06) & (V <= np.minimum(G * hi * s, G * U + G * lo * (s - 1)) + 2e-06)), 'partition screening product')
    assert K >= 2 * G * max(N)
    return obj
