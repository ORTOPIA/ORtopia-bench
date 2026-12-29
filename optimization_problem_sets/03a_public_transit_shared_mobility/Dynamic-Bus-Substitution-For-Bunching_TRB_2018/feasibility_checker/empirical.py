"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'empirical_01') != 'empirical_01':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Threshold policy, dispatch availability and reachability on 64 fixed holdout paths, reporting sample mean', 'optimality_checked': False, 'value': score}
import numpy as np

def verify(c, d):
    threshold = d['threshold_seconds']
    if not all((term in d['decision_rule'] for term in ('available and reachable standby', 'largest absolute schedule deviation strictly exceeding threshold', 'ties by lowest rank', 'Null threshold always idles'))):
        raise NotImplementedError('Unknown dispatch rule')
    assert threshold is None or type(threshold) in (int, float)
    assert threshold in c['decision_thresholds_seconds']
    L = c['L']
    H = L / 2
    E = c['E']
    V = c['derived']['V']
    A = c['A']
    B = c['B']
    lam = c['lambda']
    delta = c['Delta']

    def order(y, o):
        if y[1] > y[0]:
            y.reverse()
            o.reverse()
        if y[0] - y[1] > L:
            winding = math.floor(y[0] / L) + math.floor(y[1] / L)
            h, extra = divmod(winding, 2)
            z = [q % L for q in y]
            if (z[0] < z[1]) != (extra == 1):
                z.reverse()
                o.reverse()
            y[:] = [z[0] + (h + extra) * L, z[1] + h * L]

    def eval_one(pathnoise, threshold):
        y = [H - c['initial_state']['epsilon'][0], 0.0]
        oc = c['initial_state']['O'][:]
        res = park = 0.0
        cost = [0.0] * 5
        actions = []
        for ep in range(c['epochs']):
            begin = ep * delta
            end = begin + delta
            plan = [H + V * begin, V * begin]
            target = [H + V * end, V * end]
            arc = [abs((park - v + L / 2) % L - L / 2) for v in target]
            err = [abs(plan[j] - y[j]) * 10 / V for j in range(2)]
            possible = [j for j in (0, 1) if res == 0 and arc[j] <= E * delta and (threshold is not None) and (err[j] > threshold)]
            act = max(possible, key=lambda j: err[j]) if possible else -1
            actions.append(act)
            if act >= 0:
                assert res == 0 and arc[act] <= E * delta and (err[act] > threshold)
            for tick in range(begin, end):
                gap = [(y[1] - y[0]) % L, (y[0] - y[1]) % L]
                for j in range(2):
                    vel = E * (1 - lam * B * gap[j])
                    rate = vel / H * (2 - vel / H)
                    delay = max((H * (1 - j) + tick * V - y[j]) / V, 0.0)
                    cost[0] += 0.5 * c['mu'] * lam * gap[j] ** 2 / vel
                    cost[1] += c['mu'] * delay * oc[j] * rate
                    oc[j] = max(oc[j] * (1 - rate), 0.0) + lam * gap[j]
                    y[j] += vel + pathnoise[tick, j]
                order(y, oc)
            park = 0.0
            res = max(0.0, res - delta)
            if act >= 0:
                j = act
                cost[2] += c['c_M'] * arc[j] / E
                park = y[j]
                res = H / E + A * oc[j]
                cost[3] += c['c_M'] * res
                density = oc[j] / H ** 2
                rem = H
                initial_eps = target[j] - park
                for k in range(math.ceil(res)):
                    step = min(1.0, res - k)
                    speed = 1 / (1 / E + max(A * density * (2 * rem - 1), 0.0))
                    departed = min(speed, rem) if step > 0 and oc[j] > 0 else 0.0
                    late = max((initial_eps + k * V - H + rem) / V, 0.0)
                    cost[4] += c['mu'] * step * late * density * departed * (2 * rem - departed)
                    rem -= departed
                y[j] = target[j]
                oc[j] = 0.0
                order(y, oc)
        return (sum(cost), actions, cost)

    def batch(seed, n, threshold):
        noise = np.random.Generator(np.random.PCG64(seed)).standard_normal((c['steps'], n, 2)) * c['sigma']
        return [eval_one(noise[:, i, :], threshold) for i in range(n)]
    assert c['N'] == 2 and c['M'] == 1 and (c['epochs'] * delta == c['steps'] and c['steps']>=1440 and c['epochs']>=60 and type(delta)==int and delta>0)
    assert c['initial_state']['tau_R']==[0.] and c['initial_state']['y_R']==[0.]
    if c.get('reachability_all_locations') or c['steps']!=1440:
        assert E*delta >= H and E*(1-lam*B*L)>0
    costs = batch(50202, 64, threshold)
    assert all((len(actions) == c['epochs'] and math.isfinite(cost) for cost, actions, _ in costs))
    return math.fsum((cost for cost, _, _ in costs)) / len(costs)
