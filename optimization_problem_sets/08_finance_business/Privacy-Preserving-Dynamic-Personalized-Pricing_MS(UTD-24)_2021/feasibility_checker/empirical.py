"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0498-FOOD23-PRIVATE-MLE-PRICING-v2') != 'P0498-FOOD23-PRIVATE-MLE-PRICING-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def market(d):
    import numpy as np
    a = d['regime_magnitude']
    intercept = {}
    for c, h in d['histograms'].items():
        base = np.array([sum((n for v, n in h.items() if v != 'refuse' and int(v) >= p)) / sum(h.values()) for p in range(401)])
        z = np.cosh(a) * (1 - 2 * base)
        u = 2 * base / (np.sqrt(z * z + 4 * base * (1 - base)) + z)
        with np.errstate(divide='ignore'):
            intercept[c] = np.log(u)
    return intercept

def logistic(z):
    import numpy as np
    return 1 / (1 + np.exp(-z))

def simulate(d, x, N, seed):
    import numpy as np
    from statistics import NormalDist
    par = d['algorithm']
    rng = np.random.Generator(np.random.PCG64(seed))
    cs = d['contexts']
    T = len(cs)
    K = math.ceil(math.log2(T))
    dc = par['delta1'] / (2 * K)
    ec = par['eps1'] / (2 * K * math.log(1 / dc))
    sigma = math.sqrt(2 * math.log(1.25 / dc)) / ec
    limit = par['D_infty']
    a = par['delta2'] / (2 * limit)
    e = par['eps2'] / (2 * math.sqrt(2 * limit * math.log(1 / a)))
    r = max(par['rho'], 2 * par['K'] * par['G'] / e)
    nu = (par['BY'] + 1) * par['G'] * math.sqrt(8 * math.log(2 / a) + 4 * e) / e
    cuts = np.array([NormalDist().inv_cdf(i / d['bins']) * nu / r for i in range(1, d['bins'])])
    hidden = np.repeat([-d['regime_magnitude'], d['regime_magnitude']], N // 2)
    features = np.array([-1 if c == 'early' else 1 for c in cs])
    first = rng.random(N) * 400
    buys = rng.random((T, N))
    cov = rng.standard_normal((T - 1, N)) * sigma
    noise = rng.standard_normal((limit, N)) * nu
    B = market(d)
    U = np.asarray(x).reshape(T - 1, d['bins'])
    prior = np.empty((T, N))
    sum_y = np.zeros(N)
    nodes = np.zeros((K, N))
    calls = np.zeros(N, dtype=int)
    accepted = np.full(N, float(par['rho']))
    theta = np.zeros(N)
    frequency = []
    expected = 0.0
    realized = 0.0
    changed = 0
    for t, c in enumerate(cs):
        f = features[t]
        if t == 0:
            p = first
        else:
            u = (t & -t).bit_length() - 1
            nodes[:u] = 0
            nodes[u] = cov[t - 1]
            A = t + par['rho'] + nodes.sum(axis=0)
            idx = np.flatnonzero((A > 2 * accepted) & (calls < limit))
            if idx.size:
                w = noise[calls[idx], idx]
                multiplier = features[:t, None]
                offsets = prior[:t, idx]
                z = np.clip(-w / r, -2.0, 2.0)
                for it in range(10):
                    mu = logistic(offsets + multiplier * z)
                    g = (mu * multiplier).sum(axis=0) - sum_y[idx] + r * z + w
                    dz = g / (r + (mu * (1 - mu)).sum(axis=0))
                    new = np.clip(z - dz, -2.0, 2.0)
                    if np.max(np.abs(new - z)) < 1e-12:
                        z = new
                        break
                    z = new
                else:
                    raise ValueError('private likelihood fit failed')
                theta[idx] = z
                accepted[idx] = A[idx]
                calls[idx] += 1
            state = np.searchsorted(cuts, theta, side='right')
            frequency.append(np.bincount(state + d['bins'] * (hidden > 0), minlength=d['bins'] * 2).reshape(2, -1))
            top = U[t - 1, state]
            p = top.copy()
            bonus = par['gamma'] / np.sqrt(accepted)
            best = np.minimum(1, top * logistic(B[c][top] + f * theta) / 400 + bonus)
            for q0 in sorted((int(v) for v in d['histograms'][c] if v != 'refuse'), reverse=True):
                if q0 >= top.max() or q0 < top.min() - d['width']:
                    continue
                q = np.full_like(top, q0)
                score = np.minimum(1, q * logistic(B[c][q] + f * theta) / 400 + bonus)
                mask = (score > best) & (q < top) & (q >= top - d['width'])
                p[mask] = q[mask]
                best[mask] = score[mask]
            changed += int(np.count_nonzero(top != p))
        prior[t] = B[c][np.ceil(p).astype(int)]
        prob = logistic(prior[t] + f * hidden)
        y = buys[t] < prob
        sum_y += f * y
        expected += float((p * prob).sum() / N)
        realized += float((p * y).sum() / N)
    freq = np.stack(frequency)
    return (expected, freq, dict(realized_cents=realized, mean_fits=float(calls.mean()), UCB_changes=changed, visited_cells=int(np.count_nonzero(freq.sum(axis=1))), paths=N))

def size(d):
    return (len(d['contexts']) - 1) * d['bins']

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def evaluate(d, x):
    require(min(x) >= 1, 'positive price')
    m = d['bins']
    temporal = spatial = 0
    for i, z in enumerate(x):
        if i >= m:
            require(abs(x[i - m] - z) <= d['move_cents'], f'calendar ramp {i}')
            temporal += 1
        if i % m:
            require(abs(x[i - 1] - z) <= d['bin_cents'], f'estimate ramp {i}')
            spatial += 1
    score, _, audit = simulate(d, x, d['evaluation_paths'], d['algorithm']['diagnostic_seed'])
    evaluate.last = audit
    return (score, dict(calendar_ramp=temporal, estimate_ramp=spatial))

def _candidate_score(d, x):
    require(type(x) is list and len(x) == size(d), 'decision vector length')
    require(all((type(v) is int and 0 <= v <= d['max_tick'] for v in x)), 'integer decision range')
    score, rows = evaluate(d, x)
    require(math.isfinite(score), 'non-finite score')
    return score
