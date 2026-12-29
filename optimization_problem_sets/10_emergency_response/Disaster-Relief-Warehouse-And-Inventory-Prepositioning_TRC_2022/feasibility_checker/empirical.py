"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes(),parse_float=Decimal)
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0464-R2-TAINAN-MOMENTS') != 'P0464-R2-TAINAN-MOMENTS':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from decimal import Decimal

def need(ok, reason):
    if not ok:
        raise ValueError(reason)

def known(ok, reason):
    if not ok:
        raise NotImplementedError(reason)

def evaluate(d, v):
    need(type(v) == dict and set(v) == set(d['fields']), 'decision fields')
    for key, count in d['fields'].items():
        values = v[key]
        need(type(values) == list and len(values) == count, 'length ' + key)
        rule = d['domain'].get(key, [0, 1000000000.0])
        for i, t in enumerate(values):
            need(type(t) in (int, Decimal) and (len(rule) < 3 or type(t) == int), 'type ' + key)
            need(rule[0] <= t <= rule[1], 'domain ' + key + ' ' + str(i))
            if isinstance(t, Decimal):
                need(float(t) != 0 or not t, 'underflow')
                values[i] = float(t)
    try:
        return primal(d, v)[0]
    except ImportError as exc:
        raise NotImplementedError('The submitted policy certificate was inconclusive. Full separation needs Gurobi.') from exc
    except Exception as exc:
        if type(exc).__module__.startswith('gurobipy'):
            raise NotImplementedError('The policy certificate was inconclusive and exact Gurobi separation was unavailable.') from exc
        raise

def avg(t):
    return t[0] + (t[1] - t[0]) * t[2]

def charges(d, v):
    terms = [v['delta'][0]]
    for i, r in enumerate(d['sites']):
        terms.append(v['open'][i] * r['fixed'] + v['occurrence'][i] * r['q'] + v['gamma'][i] * avg(r['rho']))
        for g in range(2):
            k = 2 * i + g
            terms.append(v['stock'][k] * d['acquire'][g] + v['alpha'][k] * avg(r['d'][g]) + v['phi'][k] * avg(r['M'][g]))
    terms.extend((t * avg(a[-1]) for t, a in zip(v['tau'], d['roads'])))
    return math.fsum(terms)

def envelope(d, v):
    Z = v['stock']
    n = len(d['sites'])
    eps = 0.0
    I = [0.0] * (2 * n)
    O = [0.0] * (2 * n)
    pay = [0.0] * n
    bound = []
    for h, (i, j, c, nom, V) in enumerate(d['roads']):
        a, b = v['policy'][2 * h:2 * h + 2]
        if d['volume'][0] * a + d['volume'][1] * b > min(nom, V[0]) + eps:
            return math.inf
        O[2 * i] += a
        O[2 * i + 1] += b
        I[2 * j] += a
        I[2 * j + 1] += b
        pay[j] += c * (d['volume'][0] * a + d['volume'][1] * b)
        bound.append(max((-v['tau'][h] * u for u in V[:2])))
    for i, r in enumerate(d['sites']):
        worst = -math.inf
        for q in (0, 1):
            for R in r['rho'][:2]:
                val = q * (pay[i] - v['occurrence'][i]) - R * v['gamma'][i]
                for g in range(2):
                    k = 2 * i + g
                    if O[k] > r['rho'][0] * Z[k] + eps:
                        return math.inf
                    penalty = d['unmet'][g]
                    proc = d['procure'][g]

                    def net(D, M, x):
                        u = q * (D - R * Z[k] - I[k]) - (1 - q) * Z[k] + x
                        return max(-d['hold'][g] * u, proc * u, penalty * u - (penalty - proc) * q * M) - D * v['alpha'][k] - M * v['phi'][k]
                    val += max((net(D, M, x) for D in r['d'][g][:2] for M in r['M'][g][:2] for x in (0, O[k])))
                worst = max(worst, val)
        bound.append(worst)
    return math.fsum(bound)

def primal(d, v):
    for i, r in enumerate(d['sites']):
        need(d['volume'][0] * v['stock'][2 * i] + d['volume'][1] * v['stock'][2 * i + 1] <= r['S'] * v['open'][i] + 2e-06, 'storage')
    least = [v['delta'][0]]
    for i, r in enumerate(d['sites']):
        least.extend([min(v['occurrence'][i], 0), min((t * v['gamma'][i] for t in r['rho'][:2]))])
        for g in range(2):
            for key, f in [('d', 'alpha'), ('M', 'phi')]:
                least.append(min((t * v[f][2 * i + g] for t in r[key][g][:2])))
    least.extend((min((t * u for u in edge[-1][:2])) for t, edge in zip(v['tau'], d['roads'])))
    need(math.fsum(least) >= -2e-06, 'negative epigraph support')
    ub = envelope(d, v)
    delta = v['delta'][0]
    mode = 'full_support_policy_certificate'
    if ub > delta + 2e-06:
        ub = separate(d, v)
        mode = 'joint_adversary_bound'
        need(ub <= delta + 2e-06, 'robust epigraph violated or not certified')
    return (charges(d, v), dict(mode=mode, epigraph_upper=ub, epigraph_slack=delta - ub, opened=sum(v['open']), shipping_arcs=sum((a + b > 1e-06 for a, b in zip(v['policy'][::2], v['policy'][1::2])))))

def gurobi(tag):
    import gurobipy as gp
    e = gp.Env(empty=True)
    e.setParam('OutputFlag', 0)
    e.start()
    m = gp.Model(tag, env=e)
    m.Params.Threads = 1
    m.Params.TimeLimit = 3600
    m.Params.FeasibilityTol = 1e-08
    m.Params.OptimalityTol = 1e-08
    return m

def separate(d, v):
    import gurobipy as gp
    model = gurobi('joint_separation')
    model.Params.MIPGap = 0
    model.Params.BestObjStop = v['delta'][0] + 3e-06
    model.Params.BestBdStop = v['delta'][0] + 1e-06
    n = len(d['sites'])
    B = gp.GRB.BINARY
    q = model.addVars(n, vtype=B)
    beta = {}
    expr = gp.LinExpr()

    def product(flag, val, lb, ub):
        t = model.addVar(lb=min(lb, 0), ub=max(ub, 0))
        model.addConstr(t >= lb * flag)
        model.addConstr(t <= ub * flag)
        model.addConstr(t >= val - ub * (1 - flag))
        model.addConstr(t <= val - lb * (1 - flag))
        return t

    def choose(triple, y, low, high):
        z = model.addVar(vtype=B)
        return triple[0] * y + (triple[1] - triple[0]) * product(z, y, low, high)
    for i, site in enumerate(d['sites']):
        expr -= v['occurrence'][i] * q[i]
        gamma = -v['gamma'][i]
        yr = gp.LinExpr(gamma)
        a = b = gamma
        for g in range(2):
            k = 2 * i + g
            Z = v['stock'][k]
            lo = -d['hold'][g]
            hi = d['unmet'][g]
            cost = d['procure'][g]
            be = beta[i, g] = model.addVar(lb=lo, ub=hi)
            u = product(q[i], be, lo, hi)
            mult = model.addVar(lb=cost - hi, ub=0)
            model.addConstr(mult + be <= cost)
            pm = product(q[i], mult, cost - hi, 0)
            al = v['alpha'][k]
            ph = v['phi'][k]
            expr += choose(site['d'][g], u - al, lo - al, hi - al) + choose(site['M'][g], pm - ph, cost - hi - ph, -ph) - Z * (be - u)
            yr -= Z * u
            a -= Z * hi
            b -= Z * lo
        expr += choose(site['rho'], yr, a, b)
    for index, (i, j, rate, nom, V) in enumerate(d['roads']):
        need(0 <= V[0] <= V[1] <= nom, 'capacity support')
        hit = model.addVar(vtype=B)
        model.addConstr(hit >= q[i])
        model.addConstr(hit >= q[j])
        model.addConstr(hit <= q[i] + q[j])
        H = max(((d['hold'][g] + d['unmet'][g]) / d['volume'][g] for g in range(2)))
        price = model.addVar(ub=H)
        for g in range(2):
            model.addConstr(beta[j, g] - beta[i, g] <= d['volume'][g] * (rate + price))
        active = product(hit, price, 0, H)
        tau = v['tau'][index]
        expr += -nom * (price - active) + choose(V, -active - tau, -H - tau, -tau)
    model.setObjective(expr, gp.GRB.MAXIMIZE)
    model.optimize()
    if model.SolCount and model.ObjVal > v['delta'][0] + 2e-06:
        raise ValueError('counterexample to worst-case epigraph')
    known(model.SolCount > 0 and model.Status in (gp.GRB.OPTIMAL, gp.GRB.USER_OBJ_LIMIT, gp.GRB.TIME_LIMIT) and math.isfinite(model.ObjBound) and (abs(model.ObjBound) < 1e+50), 'no valid separation certificate')
    known(model.ObjBound <= v['delta'][0] + 2e-06, 'unverified separation bound')
    return model.ObjBound
