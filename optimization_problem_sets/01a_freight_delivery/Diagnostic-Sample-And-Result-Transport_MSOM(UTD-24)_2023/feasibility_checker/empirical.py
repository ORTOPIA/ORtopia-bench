"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0008-NHLS-TAMBO-5YR' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0008-NHLS-TAMBO-5YR') != 'P0008-NHLS-TAMBO-5YR':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0008(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Daily tours, stock, lag, budgets and sample turnaround', 'optimality_checked': False, 'value': score}
import collections
Counter = collections.Counter

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def check_P0008(x, d):
    D = x['distance_km']
    T = len(x['days'])
    n = len(D) - 1
    M = x['M']
    names = ['hub'] + [f'clinic{j}' for j in range(1, n)] + ['lab']
    idx = {k: i for i, k in enumerate(names)}
    arcs = collections.defaultdict(set)
    km = first = 0
    for key, a in list(d.items()):
        if key.startswith('x[') and a != 0:
            i, j, t = key[2:-1].split(',')
            i, j, t = (idx[i], idx[j], int(t))
            require(i != j and a == 1 and (1 <= t <= T) and (n not in (i, j) or 0 in (i, j)), 'arc validity')
            arcs[t].add((i, j))
    compact = d if 'tour_by_type' in d else None
    if compact is not None:
        require(set(d)=={'tour_by_type','overrides'} and set(d['tour_by_type'])==set(x['day_type']) and set(d['overrides'])<={str(i) for i in range(1,T+1)}, 'tour encoding')
    prev = [[0] * 15 for _ in range(n)]
    z = 0
    for t, (_, kind) in enumerate(x['days'], 1):
        rule = x['day_type'][kind]
        R = rule['R_km']
        H = rule['H']
        if compact is not None:
            paths = compact['overrides'].get(str(t),compact['tour_by_type'][kind])
            require(isinstance(paths,list),'tour list')
            seen=set()
            v=[0]*(n+1);g=[row[0] for row in D];h=[0]*(n+1)
            v[0]=int(bool(paths))
            for path in paths:
                require(isinstance(path,list) and path and (n not in path or path==[n]),'empty or mixed tour')
                last=dist=0
                for step,j in enumerate(path):
                    require(type(j)==int and 1<=j<=n and j not in seen,'repeated or unknown stop')
                    seen.add(j);arcs[t].add((last,j));dist+=D[last][j];last=j
                    v[j]=1;h[j]=step;g[j]=dist
                arcs[t].add((last,0))
        else:
            v = [d.get(f'visit[{i},{t}]', 0) for i in names]
            g = [d.get(f'g[{i},{t}]', 0) for i in names]
            h = [d.get(f'h[{i},{t}]', 0) for i in names]
        a = arcs[t]
        out = Counter((i for i, j in a))
        ins = Counter((j for i, j in a))
        require(out[0] == ins[0] and out[0] <= rule['c'] and (v[0] == bool(out[0])), 'hub balance')
        for i in range(1, n + 1):
            require(out[i] == ins[i] == v[i] and v[i] in [0, 1], 'visit balance')
            require(0 <= h[i] <= H - 1 and D[i][0] <= g[i] <= R - D[0][i], 'route bounds')
        for i, j in a:
            km += D[i][j]
            if t <= 7:
                first += D[i][j]
            if i and j:
                require(h[j] - h[i] >= 1 and g[j] - g[i] >= D[i][j], 'arc order')
        inv = 0
        for i in range(n):
            old = prev[i]
            ps = old[8:]
            if compact is not None:
                flow=[rule['u'][i],ps[0]*v[i],old[1],ps[2]*v[n],old[3],ps[4]*v[n],old[5],ps[6]*v[i]]
                fs=flow+[ps[k]+flow[k]-flow[k+1] for k in range(7)]
            else:
                fs = [d.get(f'{k}[{names[i]},{t},{j}]', 0) for k, m in [('flow', 8), ('stock', 7)] for j in range(1, m + 1)]
            f = fs[:8]
            s = fs[8:]
            require(min(fs) >= 0 and all(int(a)==a for a in fs) and (f[0] == rule['u'][i]) and (f[2:7:2] == old[1:6:2]), 'stage flow or lag')
            for k, w in [(1, v[i]), (3, v[n]), (5, v[n]), (7, v[i])]:
                require(f[k] <= M * w and f[k] <= ps[k - 1] and (f[k] >= ps[k - 1] - M * (1 - w)), 'visit and inventory')
            require(all((s[k] == ps[k] + f[k] - f[k + 1] for k in range(7))), 'stock balance')
            inv += sum(s)
            prev[i] = fs
        z += inv
    require(km <= x['budget_km'], 'five_year')
    require(first <= x['first_week_budget_km'], 'first_week')
    from fractions import Fraction
    return z/T + sum(float(Fraction(x['rho_k'][k])) * row[8+k] for row in prev for k in range(7))
