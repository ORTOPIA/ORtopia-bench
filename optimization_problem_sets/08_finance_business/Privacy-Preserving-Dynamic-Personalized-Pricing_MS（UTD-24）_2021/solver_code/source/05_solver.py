import argparse
import hashlib
import json
import math
import random
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


SCALE = 10**18
PRICE_DEN = 2**53
K = 2 + math.exp(2) + math.exp(-2)


def box(lower, upper, denominator):
    return {'lower_numerator': lower, 'upper_numerator': upper, 'denominator': denominator}


def floor_units(q):
    return (q.numerator * SCALE) // q.denominator


def ceil_units(q):
    return -floor_units(-q)


@lru_cache(maxsize=2048)
def logistic_units(z):
    a = abs(z)
    if a > 4:
        raise ValueError('Taylor certificate requires |z| <= 4')
    term = Fraction(1)
    lower = term
    for j in range(1, 33):
        term = term * a / j
        lower += term
    upper = lower + (term * a / 33) / (1 - a / 34)
    if z < 0:
        return floor_units(1 / (1 + upper)), ceil_units(1 / (1 + lower))
    return floor_units(lower / (1 + lower)), ceil_units(upper / (1 + upper))


def logistic(z):
    return 1 / (1 + math.exp(-z))


def stream(seed, role, rep):
    digest = hashlib.sha256(f'{seed}/{role}/{rep}'.encode()).digest()
    return random.Random(int.from_bytes(digest, 'big'))


def validate(c):
    if c['schema'] != 'private_pricing_scalar_v1' or c['d'] != 1 or c['model_family'] != 'bernoulli_logit_scalar_price_independent':
        raise ValueError('The replay requires the archived scalar model')
    T, T0, cap = c['T'], c['T0'], c['D_infinity']
    if any(type(k) is not int for k in (T, T0, cap, c['replications'])):
        raise ValueError('Expected integer counts')
    if not (T >= 2 and 1 <= T0 <= T and cap >= 1 and c['replications'] >= 1):
        raise ValueError('Invalid horizon, exploration length, call cap or replication count')
    if len(c['contexts']) != T or any(not 0 <= x <= 1 for x in c['contexts']):
        raise ValueError('Invalid context sequence')
    if not (0 < c['theta_true'] <= 1 and c['rho'] >= 1 and c['gamma'] > 0):
        raise ValueError('Invalid scalar parameters')
    if not (c['eps1'] > 0 and c['eps2'] > 0 and 0 < c['delta1'] < 1 and 0 < c['delta2'] < 1):
        raise ValueError('Invalid privacy calibration for archived inputs')


def calibrate(c):
    depth = (c['T'] - 1).bit_length()
    dc = c['delta1'] / (2 * depth)
    ec = c['eps1'] / (2 * depth * math.log(1 / dc))
    cap = c['D_infinity']
    dm = c['delta2'] / (2 * cap)
    em = c['eps2'] / (2 * math.sqrt(2 * cap * math.log(1 / dm)))
    return {
        'depth': depth, 'delta_cov': dc, 'eps_cov': ec,
        'sd_cov': math.sqrt(2 * math.log(1.25 / dc)) / ec,
        'delta_mle': dm, 'eps_mle': em,
        'sd_mle': 2 * math.sqrt(8 * math.log(2 / dm) + 4 * em) / em,
        'ridge_mle': max(c['rho'], 2 * K / em),
    }


def fit(history, ridge, noise):
    def derivative(u):
        return sum(v * (logistic(v * u) - sale) for v, sale in history) + ridge * u + noise

    left, right = -2., 2.
    if derivative(left) >= 0:
        return left
    if derivative(right) <= 0:
        return right
    for _ in range(53):
        mid = (left + right) / 2
        if derivative(mid) < 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def fit_certificate(counts, estimate, ridge, noise):
    u = Fraction(estimate)
    r = Fraction(ridge)
    lower = upper = r * u + Fraction(noise)
    for feature, (count, sold) in counts.items():
        v = Fraction(feature)
        ml, mh = logistic_units(v * u)
        lower += v * (Fraction(count * ml, SCALE) - sold)
        upper += v * (Fraction(count * mh, SCALE) - sold)
    if u == -2:
        residual = max(0, -lower)
    elif u == 2:
        residual = max(0, upper)
    else:
        residual = max(-lower, upper)
    return {
        'gradient': box(floor_units(lower), ceil_units(upper), SCALE),
        'distance_to_exact_fit_upper_units': ceil_units(residual / r),
        'objective_gap_upper_units': ceil_units(residual**2 / (2 * r)),
        'units_denominator': SCALE,
    }


def maximizers(feature, estimate, cache, gamma):
    slope = logistic(feature * estimate)
    bonus = gamma * feature / math.sqrt(cache)
    lower = min(1., max(0., (1 - bonus) / slope))
    return lower, 1.


def ideal_bounds(means, T0):
    lows, highs = zip(*means)
    def revenue_units(values):
        return sum(values[:T0]) + 2 * sum(values[T0:])
    return {
        'ideal_expected_online_revenue': box(revenue_units(lows), revenue_units(highs), 2 * SCALE),
        'known_parameter_benchmark': box(sum(lows), sum(highs), SCALE),
        'ideal_expected_regret': box(sum(lows[:T0]), sum(highs[:T0]), 2 * SCALE),
        'ideal_regret_variance': box(sum(v*v for v in lows[:T0]), sum(v*v for v in highs[:T0]), 12 * SCALE**2),
    }


def path_bounds(prices, means):
    rev_lo = rev_hi = reg_lo = reg_hi = 0
    for price, (lo, hi) in zip(prices, means):
        weight = int(price * PRICE_DEN)
        rev_lo += weight * lo
        rev_hi += weight * hi
        reg_lo += (PRICE_DEN - weight) * lo
        reg_hi += (PRICE_DEN - weight) * hi
    return {
        'predictable_revenue': box(rev_lo, rev_hi, SCALE * PRICE_DEN),
        'regret': box(reg_lo, reg_hi, SCALE * PRICE_DEN),
    }


def replay(c, rep, cal, means):
    explore, cov, perturb, purchase = (stream(c['random_seed'], role, rep) for role in ('explore', 'cov', 'mle', 'purchase'))
    depth = cal['depth']
    raw = [0.] * depth
    noisy = [0.] * depth
    prefix = [0.]
    # Index zero is padding for the independent block check. No R_0 is emitted or read.
    node_noise = [0.]
    releases = []
    fits = []
    history = []
    counts = {}
    prices = []
    left_ends = []
    sales = []
    cache = c['rho']
    estimate = 0.
    realized = compensator = regret = 0.
    max_block_error = max_release_error = 0.
    for n, x in enumerate(c['contexts'], 1):
        v = (1 + x) * .5
        if n <= c['T0']:
            price = explore.random()
        else:
            candidate = releases[-1] + c['rho']
            if candidate > 2 * cache and len(fits) < c['D_infinity']:
                w = perturb.gauss(0, cal['sd_mle'])
                estimate = fit(history, cal['ridge_mle'], w)
                cache = candidate
                fits.append({
                    'n': n, 'release_period': n - 1, 'cache': cache, 'w': w, 'theta': estimate,
                    'certificate_for_recorded_fit_inputs': fit_certificate(counts, estimate, cal['ridge_mle'], w),
                })
            left, price = maximizers(v, estimate, cache, c['gamma'])
            left_ends.append(left)
        # Environment and evaluation occur after the offer.
        mean = logistic(v * c['theta_true'])
        sale = int(purchase.random() < mean)
        prices.append(price)
        sales.append(sale)
        realized += price * sale
        compensator += price * mean
        regret += (1 - price) * mean
        history.append((v, sale))
        count, sold = counts.get(v, (0, 0))
        counts[v] = (count + 1, sold + sale)
        if n < c['T']:
            width = n & -n
            level = width.bit_length() - 1
            raw[level] = v * v + sum(raw[:level])
            for j in range(level):
                raw[j] = noisy[j] = 0.
            w_cov = cov.gauss(0, cal['sd_cov'])
            noisy[level] = raw[level] + w_cov
            release = sum(value for j, value in enumerate(noisy) if n & (1 << j))
            releases.append(release)
            node_noise.append(w_cov)
            prefix.append(prefix[-1] + v * v)
            max_block_error = max(max_block_error, abs(raw[level] - (prefix[n] - prefix[n-width])))
            end = n
            blocks = []
            while end:
                start = end - (end & -end)
                blocks.append((prefix[end] - prefix[start]) + node_noise[end])
                end = start
            max_release_error = max(max_release_error, abs(release - sum(blocks)))
    return {
        'replication_id': rep, 'actions': prices, 'sales': sales,
        'adaptive_argmax_left_endpoints': left_ends,
        'node_perturbations_in_time_order': node_noise[1:], 'releases_R1_through_R_T_minus_1': releases,
        'mle_calls': fits, 'max_direct_block_difference': max_block_error,
        'max_direct_release_difference': max_release_error, 'realized_revenue': realized,
        'predictable_revenue': compensator, 'regret': regret, 'path_bounds': path_bounds(prices, means),
    }


def companion_control():
    results = {}
    for price in (Fraction(1, 2), Fraction(21, 40), Fraction(1)):
        lo, hi = logistic_units(-2 - 2 * price)
        results[str(price)] = box(price.numerator * lo, price.numerator * hi, price.denominator * SCALE)
    interior, end = results['21/40'], results['1']
    if interior['lower_numerator'] * end['denominator'] <= end['upper_numerator'] * interior['denominator']:
        raise ArithmeticError('Companion revenue comparison failed')
    return {'context': -1, 'expected_revenue_bounds_by_price': results}


def solve(c, instance_id, input_digest):
    validate(c)
    cal = calibrate(c)
    theta = Fraction(c['theta_true'])
    means = [logistic_units(theta * (1 + Fraction(x)) / 2) for x in c['contexts']]
    paths = [replay(c, rep, cal, means) for rep in range(1, c['replications'] + 1)]
    numeric_means = [logistic(c['theta_true'] * ((1 + x) * .5)) for x in c['contexts']]
    benchmark = math.fsum(numeric_means)
    loss = math.fsum(numeric_means[:c['T0']]) / 2
    return {
        'instance_id': instance_id, 'input_sha256': input_digest, 'status': 'policy_evaluated',
        'd': c['d'], 'T': c['T'], 'T0': c['T0'],
        'release_convention': 'one horizon-T tree, decision n reads the output after observation n-1',
        'price_selection': 'largest element of the computed capped-score argmax',
        'actions_replication_id': paths[0]['replication_id'], 'actions': paths[0]['actions'],
        'replications': len(paths), 'decision_count': sum(len(path['actions']) for path in paths),
        'covariance_update_count': sum(len(path['node_perturbations_in_time_order']) for path in paths),
        'mle_call_count': sum(len(path['mle_calls']) for path in paths),
        'calibration': cal, 'bounds': ideal_bounds(means, c['T0']),
        'mean_bounds_by_period': {'denominator': SCALE, 'numerator_pairs': means},
        'expected_online_revenue': benchmark - loss, 'expected_regret': loss,
        'known_parameter_benchmark': benchmark,
        'public_price_projection_privacy_on_scalar_family': {'epsilon': 0, 'delta': 0},
        'companion_EC1_control': companion_control(),
        'synthetic_internal_replications': paths,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('limit must be in (0,3600]')
    raw = args.instance.read_bytes()
    case = json.loads(raw)
    if case.get('schema')=='full_rank_private_logistic_trajectory_v1':
        from vector_pricing import simulate
        result=simulate(case,hashlib.sha256(raw).hexdigest(),time_limit=args.time_limit)
    elif case.get('schema')=='scalar_private_pricing_longitudinal':
        from publication_check import long_run
        result=long_run(case,hashlib.sha256(raw).hexdigest(),args.time_limit,calibrate,stream,logistic,logistic_units,fit_certificate,SCALE,box)
    else:result = solve(case, case.get('instance_id', args.instance.stem), hashlib.sha256(raw).hexdigest())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8') as stream_out:
        json.dump(result, stream_out, allow_nan=False, separators=(',', ':'))
        stream_out.write('\n')


if __name__ == '__main__':
    main()
