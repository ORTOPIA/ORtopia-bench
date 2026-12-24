#!/usr/bin/env python3
import base64
import io
import json
import os
import sys
import time

for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[variable] = '1'

import numpy as np
from scipy.optimize import minimize


def variance_upper_bound(service_ticks, service_scale, traffic, signs):
    """Bound the independent and common-noise parts of the uncontrolled OU variance.

    The independent part is sum(rho)=1. For the symmetric unit-rate chain the
    environmental covariance is h h^T. Its OU aggregate variance is the
    squared L2 norm of sum(h_i exp(-mu_i s)) on s >= 0. Replace nearby mu_i by
    a common rate, integrate that squared sum exactly, and bound the error in
    L2 by the triangle inequality and ||s exp(-a s)||_2 = 1/(2 a**1.5).
    """
    rates = service_ticks / service_scale
    common_load = signs * (traffic / traffic.sum(dtype=np.int64)) * rates / 4.0
    base_tick = int(service_ticks.min())
    bin_width = 1024
    aggregation_index = (service_ticks - base_tick) // bin_width
    grouped_load = np.bincount(aggregation_index, weights=common_load)
    representative = (base_tick + (np.arange(len(grouped_load)) + 0.5) * bin_width) / service_scale
    reference = representative[aggregation_index]
    approx_variance = 0.0
    for start in range(0, len(grouped_load), 256):
        stop = start + 256
        block = 1.0 / (representative[start:stop, None] + representative[None, :])
        approx_variance += grouped_load[start:stop] @ (block @ grouped_load)
    error = np.sum(np.abs(common_load * (rates - reference)) / (2.0 * np.minimum(rates, reference)**1.5))
    return float(1.0 + (np.sqrt(max(0.0, approx_variance) + 1e-14) + error)**2)


def positive_gap(shares, band_index, signed, tail, abs_dev):
    band_balance = np.bincount(band_index, weights=signed * shares)
    band_bound = np.abs(band_balance).sum() + np.dot(tail, shares)
    raw_bound = np.dot(abs_dev, shares)
    return 1.0 - min(band_bound, raw_bound)


def score(weights, ratio, band_index, signed, tail, abs_dev, drift_sq, variance, scale):
    shares = weights.astype(np.float64) / weights.sum(dtype=np.float64)
    patience = np.dot(shares, ratio)
    gap = positive_gap(shares, band_index, signed, tail, abs_dev)
    if gap <= 0.0 or patience <= 0.0:
        return float('inf')
    return float(scale * np.dot(shares, shares) * (drift_sq / patience**2 + variance * (1.0 + 0.5 / patience) / gap**2))


def round_weights(profile):
    profile = np.maximum(profile, 0.0)
    return np.rint(profile * (1_000_000.0 / profile.max())).astype(np.int32)


def moment_relaxation(ratio, gap_coeff):
    """Return the least mean-square profile for any prescribed moments.

    For x proportional to the queue shares impose mean(r*x)=1. The two
    remaining moments are p=mean(x) and z=mean(gap_coeff*x). Shift x from
    x_base=r/mean(r*r) in the subspace orthogonal to r. Projection onto
    the two moment directions gives the minimum mean-square profile,
    relaxing nonnegativity and replacing the absolute values by a support.
    """
    q_base = 1.0 / np.mean(ratio**2)
    x_base = q_base * ratio
    moments_base = np.array([x_base.mean(), np.mean(x_base * gap_coeff)])
    directions = np.array([1.0 - moments_base[0] * ratio, gap_coeff - moments_base[1] * ratio])
    gram = (directions @ directions.T) / ratio.size
    inverse = np.linalg.inv(gram)
    return q_base, x_base, moments_base, directions, gram, inverse


def optimize_support(relaxation, drift_sq, variance):
    """Minimize q(p,z)*(b^2 + V*(1+p/2)/z^2) in two coordinates."""
    q_base, x_base, moments_base, directions, _, inverse = relaxation

    def value_gradient(moments):
        mass, gap = moments
        offset = moments - moments_base
        coeff = inverse @ offset
        squared_norm = q_base + np.dot(offset, coeff)
        noise_term = variance * (1.0 + 0.5 * mass) / gap**2
        factor = drift_sq + noise_term
        derivative = 2.0 * factor * coeff + squared_norm * np.array([
            variance / (2.0 * gap**2), -2.0 * noise_term / gap,
        ])
        return squared_norm * factor, derivative

    start = np.maximum(moments_base, [0.01, 0.01])
    result = minimize(value_gradient, start, jac=True, method='L-BFGS-B',
                      bounds=[(1e-6, None), (1e-6, None)],
                      options={'ftol': 4e-16, 'gtol': 2e-10, 'maxiter': 120})
    coeff = inverse @ (result.x - moments_base)
    return x_base + coeff @ directions, result.x, coeff, result.fun


def lower_bound_check(relaxation, moments, coeff, drift_sq, variance, target):
    """Sufficient test that an entire contraction branch cannot beat target.

    Any better policy has q <= target/b^2, which restricts the moments to
    an ellipse and bounds z away from zero. On that rectangle, bound the
    positive curvature of J = z^2/(b^2*z^2 + V*(1+p/2)) by C*dp^2 using
    its negative zz curvature and the Schur complement. The quadratic
    q dominates this curvature, so its tangent minus target*J's tangent,
    with the remaining quadratic term, gives a global lower certificate.
    """
    q_base, _, moments_base, _, gram, inverse = relaxation
    slack = target / drift_sq - q_base
    if slack <= 0.0:
        return True
    radius = np.sqrt(slack * np.diag(gram))
    min_mass = max(0.0, moments_base[0] - radius[0])
    min_noise = variance * (1.0 + 0.5 * min_mass)
    max_noise = variance * (1.0 + 0.5 * (moments_base[0] + radius[0]))
    min_gap_sq = min_noise / (target / q_base - drift_sq)
    if moments_base[1] + radius[1] < np.sqrt(min_gap_sq) - 1e-12:
        return True
    mass, gap = moments
    min_gap_sq = min(min_gap_sq, gap**2)
    min_noise = min(min_noise, variance * (1.0 + 0.5 * mass))
    max_noise = max(max_noise, variance * (1.0 + 0.5 * mass))
    curvature_margin = 3.0 * drift_sq * min_gap_sq - max_noise
    if gap <= 0.0 or curvature_margin <= 0.0:
        return False
    curvature = variance**2 / (2.0 * min_noise * drift_sq * curvature_margin)
    quadratic = inverse.copy()
    quadratic[0, 0] -= 0.5 * target * curvature
    if np.linalg.eigvalsh(quadratic)[0] <= 0.0:
        return False
    noise = variance * (1.0 + 0.5 * mass)
    denominator = drift_sq * gap**2 + noise
    inv_factor = gap**2 / denominator
    derivative = np.array([-0.5 * variance * gap**2, 2.0 * gap * noise]) / denominator**2
    residual = 2.0 * coeff - target * derivative
    phi = q_base + (moments - moments_base) @ coeff - target * inv_factor
    return bool(phi - 0.25 * residual @ np.linalg.solve(quadratic, residual) > 1e-12)


def export(output_path, weights, objective):
    if not np.isfinite(objective) or weights.max() > 1_000_000 or weights.min() < 0 or not weights.any():
        raise RuntimeError('Invalid share allocation')
    payload = io.BytesIO()
    np.savez_compressed(payload, positive_share_weights=weights)
    output = {'npz_base64': base64.b64encode(payload.getvalue()).decode('ascii'), 'objective': objective}
    tmp_path = output_path + '.tmp'
    with open(tmp_path, 'w', encoding='utf-8') as stream:
        json.dump(output, stream, separators=(',', ':'), allow_nan=False)
    os.replace(tmp_path, output_path)


def main():
    start = time.monotonic()
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    solve_until = start + max(0, seconds_left - 5)
    instance_path, output_path = sys.argv[1:3]
    with open(instance_path, 'r', encoding='utf-8') as stream:
        instance = json.load(stream)
    data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), instance['data_file'])
    with np.load(data_path, allow_pickle=False) as data:
        service_ticks = data['service_ticks'].astype(np.int64)
        ratio = data['patience_ratio_ticks'].astype(np.float64) / instance['ratio_scale']
        traffic = data['traffic_mass']
        signs = data['environment_sign']
        drift = data['raw_drift_mass'].sum(dtype=np.int64) / traffic.sum(dtype=np.int64)
    if len(ratio) != instance['classes']:
        raise ValueError('data class count does not match instance')
    service_scale = instance['service_scale']
    variance = variance_upper_bound(service_ticks, service_scale, traffic, signs)
    drift_sq = drift**2
    scale = float(instance['cost_scale'])
    band_index = service_ticks // 65536
    band_index -= band_index.min()
    upper = (service_ticks // 65536 + 1) * 65536.0
    abs_dev = np.abs(1.0 - ratio)
    signed = (service_ticks / upper) * (1.0 - ratio)
    tail = (1.0 - service_ticks / upper) * abs_dev

    def evaluate(weights):
        return score(weights, ratio, band_index, signed, tail, abs_dev, drift_sq, variance, scale)

    best_weights = round_weights(ratio)
    best_score = evaluate(best_weights)
    simple_profiles = [np.ones_like(ratio), (ratio > 1.0).astype(np.float64)]
    for profile in simple_profiles:
        if profile.any():
            weights = round_weights(profile)
            value = evaluate(weights)
            if value < best_score:
                best_weights, best_score = weights, value

    num_bands = int(band_index.max()) + 1
    patterns = [np.full(num_bands, -1.0)]
    used_patterns = set()
    certified = False
    target = None
    raw_problem = None
    raw_result = None
    if time.monotonic() < solve_until:
        raw_problem = moment_relaxation(ratio, 1.0 - abs_dev)
        raw_result = optimize_support(raw_problem, drift_sq, variance)
        weights = round_weights(raw_result[0])
        value = evaluate(weights)
        if value < best_score:
            best_weights, best_score = weights, value
    for pattern in patterns:
        if time.monotonic() >= solve_until or len(used_patterns) >= 12:
            break
        key = tuple(pattern)
        if key in used_patterns:
            continue
        used_patterns.add(key)
        band_problem = moment_relaxation(ratio, 1.0 - tail - pattern[band_index] * signed)
        band_result = optimize_support(band_problem, drift_sq, variance)
        profile, moments, coeff, _ = band_result
        weights = round_weights(profile)
        value = evaluate(weights)
        if value < best_score:
            best_weights, best_score = weights, value
        target = best_score / (scale / len(ratio)) - 5e-8
        band_cert = lower_bound_check(band_problem, moments, coeff, drift_sq, variance, target)
        raw_cert = lower_bound_check(raw_problem, raw_result[1], raw_result[2], drift_sq, variance, target)
        if band_cert and raw_cert:
            certified = True
            break
        actual_pattern = np.sign(np.bincount(band_index, weights=signed * np.maximum(profile, 0.0)))
        incumbent_pattern = np.sign(np.bincount(band_index, weights=signed * best_weights))
        for new_pattern in (actual_pattern, incumbent_pattern):
            if tuple(new_pattern) not in used_patterns and not any(np.array_equal(new_pattern, old) for old in patterns):
                patterns.append(new_pattern)

    export(output_path, best_weights, best_score)
    print(f'objective={best_score:.12f}; OU variance bound={variance:.12f}', file=sys.stderr)
    if certified:
        print(f'continuous lower bound >= {target * (scale / len(ratio)):.12f}', file=sys.stderr)


if __name__ == '__main__':
    main()
