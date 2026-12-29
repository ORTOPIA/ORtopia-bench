"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0034-South-Germany-HRS-380kV') != 'P0034-South-Germany-HRS-380kV':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade34(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import itertools
from fractions import Fraction as F

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def integ(a):
    v = num(a)
    req(abs(v - round(v)) <= 1e-06, 'nonintegral')
    return round(v)

def eq(x, y, tol=1e-06):
    return abs(num(x) - num(y)) <= tol + 1e-10 * abs(num(y))

def _replay_math1(I, Y, N, G, D, W, P):
    result = {}
    rows = columns = 0
    bounds = 0

    def add(name, x):
        nonlocal columns
        assert name not in result
        result[name] = str(x)
        columns += 1

    def check(test):
        nonlocal rows
        assert test
        rows += 1

    def box(test):
        nonlocal bounds
        assert test
        bounds += 1

    def and_rows(v, values):
        for x in values:
            check(v <= x)
        check(v >= sum(values) - len(values) + 1)
        assert all((z in (0, 1) for z in values + [v]))
    X = [Y['mask'] >> i & 1 for i in N]
    need = [F(0)] * len(N)
    left = right = 0
    multi = 0
    for i in N:
        add('x%d' % i, X[i])
        phi = []
        trips = []
        for j in N:
            prefix = '%d_%d' % (i, j)
            if i == j:
                phi.append(X[i])
                add('phi' + prefix, X[i])
                check(phi[-1] == X[i])
                continue
            base = F(2 * D[i][j], 20000)
            alts = []
            if base * F(P['kg_km']) <= F(P['tank_kg']) * (1 - F(P['reserve'])):
                alts = [(base, {i: base})]
            else:
                for k in N:
                    if k == i:
                        continue
                    first = F(D[i][j] + D[j][k], 20000)
                    last = F(D[k][i], 20000)
                    if F(P['kg_km']) * max(first, last) <= F(P['tank_kg']) * (1 - F(P['reserve'])):
                        alts.append((first + last, {k: first, i: last}))
            alts.sort(key=lambda v: v[0])
            r = next((a for a, z in enumerate(alts) if all((X[k] for k in z[1]))), None)
            w0 = int(r == None)
            lam = F(P['penalty_km']) if w0 else alts[r][0]
            add('fallback' + prefix, w0)
            add('lambda' + prefix, lam)
            a = int(lam <= base * (1 + F(P['gamma'])))
            phi.append(a)
            add('phi' + prefix, a)
            ll = psi = 0
            total = w0
            for idx, (lenkm, fuel) in enumerate(alts):
                tag = prefix + '_' + str(idx)
                use = int(r == idx)
                total += use
                ll += lenkm * use
                add('w' + tag, use)
                pi_sum = 0
                missing = next((k for k in fuel if not X[k]), None)
                for k in fuel:
                    check(use <= X[k])
                    pi = max(0, lam - lenkm) if k == missing else 0
                    val = X[k] * pi
                    pi_sum += pi
                    psi += val
                    assert pi >= 0 and val >= 0
                    add('pi' + tag + '_' + str(k), pi)
                    add('psi' + tag + '_' + str(k), val)
                    check(val <= pi)
                    check(val <= F(P['M_km']) * X[k])
                    check(val >= pi - F(P['M_km']) * (1 - X[k]))
                check(lenkm >= lam - pi_sum)
                trips.append((j, tag, lenkm, fuel, use))
            check(total == 1)
            box(F(P['penalty_km']) >= lam)
            check(ll + F(P['penalty_km']) * w0 <= lam - psi)
            check(ll + F(P['penalty_km']) * (w0 + a - 1) <= base * (1 + F(P['gamma'])))
            check(base * (1 + F(P['gamma'])) <= ll + F(P['penalty_km']) * (w0 + a))
        shares = [F(y, sum(W[i])) for y in W[i]]
        mean = sum((p * z for p, z in zip(shares, phi)))
        threshold = F(P['aspiration'])
        u = int(mean >= threshold)
        v = X[i] * u
        add('u%d' % i, u)
        add('v%d' % i, v)
        and_rows(v, [X[i], u])
        check(u * threshold <= mean)
        check(mean <= sum(shares) * u + threshold)
        variance = mean * F(25, 17) - mean ** 2
        alpha = (mean - threshold) * v
        beta = variance + alpha ** 2
        q = alpha ** 2 / beta if beta else F(0)
        add('alpha%d' % i, alpha)
        add('beta%d' % i, beta)
        add('q%d' % i, q)
        assert 0 <= q <= 1 and q + beta >= 0 and (1 - q + beta >= 0)
        assert (q - beta) ** 2 + 4 * alpha ** 2 <= (q + beta) ** 2 and (1 - q - beta) ** 2 + 4 * variance <= (1 - q + beta) ** 2
        check(q <= X[i])
        a0 = -threshold * v
        b0 = threshold ** 2 * v
        for j, k in itertools.product(N, N):
            name = '%d_%d_%d' % (i, j, k)
            delta = phi[j] * phi[k]
            eps = v * delta
            add('delta' + name, delta)
            add('epsilon' + name, eps)
            and_rows(delta, [phi[j], phi[k]])
            and_rows(eps, [v, phi[j], phi[k]])
            cov = (shares[j] * F(25, 17) if j == k else 0) - shares[j] * shares[k]
            b0 += cov * delta + shares[j] * shares[k] * eps
            if j == k:
                b0 -= 2 * threshold * shares[j] * eps
                a0 += shares[j] * eps
        check(alpha == a0)
        check(beta == b0)
        right += (1 - q) * sum((F(D[i][j], 10000) * F(17, 25) * W[i][j] for j in N))
        for j, key, lenkm, parts, use in trips:
            kappa = q * use
            add('kappa' + key, kappa)
            box(kappa >= 0)
            check(kappa <= q)
            check(kappa <= use)
            check(kappa >= q + use - 1)
            intensity = kappa * F(17, 25) * W[i][j]
            left += intensity * lenkm
            for k, leg in parts.items():
                need[k] += intensity * leg * F(89, 10000)
    check((1 - F(P['target'])) * left >= F(P['target']) * right)
    return locals()

def grade34(x, d):
    v = d.get('values', d)

    def var(*ks):
        for k in ks:
            for cand in [k, k.replace('[', '_').replace(',', '_').replace(']', '')]:
                if cand in v:
                    return num(v[cand])
        raise KeyError(ks)

    def val(k, *a):
        return var(k + '[' + ','.join(map(str, a)) + ']')
    N = range(18)
    G = range(67)
    X = [integ(val('x', i)) for i in N]
    req(set(X) <= {0, 1}, 'site binary')
    ns = _replay_math1(I=x, Y={'mask': sum((e << i for i, e in enumerate(X)))}, N=N, G=G, D=x['lengths_20k'], W=x['workers'], P=x['P'])
    r = ns['result']
    for i in N:
        req(eq(val('D', i), ns['need'][i], 1e-05), 'demand equality using registered mode share 17/25')

    def test(z, k):
        if not eq(z, r[k], 2e-06):
            raise ValueError(f'inconsistent native {k}: {z} vs {num(r[k])}')
    for i in N:
        for name in ('v', 'u', 'alpha', 'beta', 'q'):
            test(val(name, i), name + str(i))
        for j in N:
            test(val('phi', i, j), f'phi{i}_{j}')
            if 'delta[0,0,0]' in v or 'delta_0_0_0' in v:
                for k in N:
                    for name in ('epsilon', 'delta'):
                        test(val(name, i, j, k), name + f'{i}_{j}_{k}')
    idx = 0
    for t, (i, j) in enumerate(itertools.permutations(N, 2)):
        s = f'{i}_{j}'
        pair = 'w0[0,1]' in v
        test(var(f'w0[{i},{j}]', f'w0[{t}]', f'w_t{t}_r0', f'w_{t}_0'), 'fallback' + s)
        test(var(f'lambda[{i},{j}]', f'lambda[{t}]', f'lambda_t{t}'), 'lambda' + s)
        h = 0
        while f'w{s}_{h}' in r:
            for name in ('w', 'kappa'):
                if pair:
                    a = val(name, i, j, h)
                elif 'w_t0_r0' in v:
                    a = var(f'{name}_t{t}_r{h + 1}')
                elif 'w_0_0' in v:
                    a = var(f'{name}_{t}_{h + 1}')
                else:
                    a = val(name, t, idx if 'w[1,1]' in v else h)
                test(a, f'{name}{s}_{h}')
            h += 1
            idx += 1
    crf = 0.0802
    bill = 0
    theta = [val('theta', m) for m in G]
    eff = [0.0] * len(G)
    received = [0.0] * len(N)
    for ix, (a, b, physical) in enumerate(x['circuits']):
        power = var(f'p_line[{a},{b}]', f'p_line[{ix}]', f'p_flow[{ix}]', f'p_edge[{ix}]', f'p[{a},{b}]')
        u = var(f'u_line[{a},{b}]', f'u_line[{ix}]', f'u_edge[{ix}]', f'u[{a},{b}]')
        coeff = sum((380 ** 2 * num(z) / (num(x['P']['xkm']) * num(k)) for z, k in physical))
        req(eq(power, coeff * (theta[a] - theta[b]), 1e-05) and abs(power) <= u + 1e-06, 'power flow or capacity')
        eff[a] += power
        eff[b] -= power
        bill += 5590 * crf * u * sum((380 ** 2 * num(z) / num(x['P']['xkm']) for z, k in physical)) / coeff
    for m in G:
        h = var(f'ph[{m}]', f'p_h[{m}]')
        imp = var(f'pimp[{m}]', f'p_i[{m}]')
        pc = var(f'pc[{m}]', f'p_c[{m}]')
        z = val('z', m)
        ship = 0
        for i in N:
            f = val('f', m, i)
            req(f >= -1e-06, 'ship lower')
            received[i] += f
            ship += f
            bill += 365 * 0.007 * f * x['deliver_dm'][m][i] / 10000
        req(min(h, imp, pc, z) >= -1e-06 and pc <= z + 1e-06 and (h <= num(x['hydro_mw'][m]) * num(x['P']['run_share']) + 1e-06), 'generation capacity')
        req(eq(eff[m] + pc, h + imp) and eq(24 * pc, ship / 20), 'node balance')
        bill += 420000 * crf * z + 365 * 24 * (10.92 * h + 66.3 * imp)
    for i in N:
        z = val('y', i)
        q = val('D', i)
        req(eq(q, ns['need'][i], 1e-05) and q <= z + 1e-06 and (z <= 200 * x['units'][i] * X[i] + 1e-06) and eq(q, received[i], 1e-05), 'hydrogen demand, delivery or capacity')
        bill += 3370 * crf * z
    return bill
