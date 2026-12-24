"""Solve P0477 by eliminating its moment and epigraph blocks analytically."""

import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

for thread_setting in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS',
                       'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[thread_setting] = '1'


def moments(population):
    """Calculate population covariance from exact integer sufficient statistics."""
    count = population['n']
    totals = population['sum']
    denominator = 1000 * count
    return (np.array([total / denominator for total in totals]),
            np.array([[(count * cross - totals[row] * totals[col]) / denominator**2
                       for col, cross in enumerate(cross_row)]
                      for row, cross_row in enumerate(population['cross'])]))


class Model:
    def __init__(self, instance):
        stages = sorted(instance['stages'], key=lambda stage: stage['offset'])
        self.offsets = [stage['offset'] for stage in stages]
        self.count = len(stages)
        if self.offsets != list(range(self.offsets[0], self.offsets[0] + self.count)):
            raise ValueError('Stage offsets must be consecutive')
        self.step = float(Fraction(instance['dt']))
        tau = float(instance['tau_min'])
        self.observed = np.array(instance['x_obs_mm'], dtype=float) / 1000
        self.minimum = float(instance['u_min'])
        self.maximum = float(instance['u_max'])
        self.gamma3 = float(Fraction(instance['gamma3']))
        population = instance['static_joint']
        self.mu, self.covariance = moments(population)
        self.exact_mu = [Fraction(total, 1000 * population['n']) for total in population['sum']]
        self.exact_tau = Fraction(str(instance['tau_min']))
        gamma4 = float(Fraction(instance['gamma4']))
        mean_outer = np.outer(self.mu, self.mu)
        self.q_coeff = gamma4 * self.covariance - mean_outer
        self.factor = np.linalg.cholesky(self.q_coeff + 0.25 * mean_outer)
        mahalanobis = self.mu @ np.linalg.solve(self.covariance, self.mu)
        if 2 * np.sqrt(self.gamma3) < np.sqrt(gamma4) + 1.5 * np.sqrt(mahalanobis):
            raise ValueError('This instance does not satisfy the exact p=0 reduction test')
        self.constant = self.count * np.trace(self.q_coeff)
        self.mixed = np.array([[1, tau], [0, 1], [1, 0], [0, 1]])
        stage_idx = np.arange(self.count)
        position = self.observed[0] + stage_idx * self.step * self.observed[1]
        speed = np.full(self.count, self.observed[1])
        lag = stage_idx[:, None] - np.arange(self.count - 1)
        pos_coeff = np.maximum(lag - 0.5, 0) * self.step**2
        vel_coeff = (lag > 0) * self.step
        state_coeff = np.stack((pos_coeff, vel_coeff), axis=1)
        w_base = 2 * np.column_stack((position, speed)) @ self.mixed.T - self.mu
        w_coeff = 2 * (self.mixed @ state_coeff)
        self.norm_base = w_base @ self.factor
        self.norm_coeff = self.factor.T @ w_coeff
        self.linear_base = -0.5 * np.sum(w_base @ self.mu)
        self.linear_coeff = -0.5 * np.sum(self.mu @ w_coeff, axis=0)
        mean_pairs, covariance_pairs = zip(*(moments(stage['ipv']) for stage in stages))
        mean_pos = np.array(mean_pairs)[:, 0]
        variance = np.maximum(np.array(covariance_pairs)[:, 0, 0], 0)
        red = np.array([stage['signal'] == 0 for stage in stages])
        gamma1, gamma2 = (float(Fraction(instance[key])) for key in ('gamma1', 'gamma2'))
        red_upper = mean_pos - instance['s_jam'] - np.sqrt(variance * gamma1 / (1 - gamma1))
        headway_upper = mean_pos - instance['s_jam'] - np.sqrt(variance * gamma2 / (1 - gamma2))
        self.red = red
        self.red_upper = red_upper
        self.headway_upper = headway_upper
        self.speed_limit = float(instance['v_limit'])
        self.rows = np.concatenate((pos_coeff[red], pos_coeff + tau * vel_coeff, vel_coeff))
        self.upper = np.concatenate((red_upper[red] - position[red],
                                     headway_upper - position - tau * speed,
                                     instance['v_limit'] - speed))

    def cost(self, control):
        """Return the reduced value and gradient, scaled and minus the constant.

        For H=Q-I and w=2Cx-mu, the first Schur term expands into
        (w-p)^T H^+ (w-p)/4 - mu^T(w-p)/2 + mu^T H mu/4.
        Minimizing over H adds the norm of w-p in the reduced matrix;
        minimizing the second block adds 2 sqrt(gamma3) ||p||_Sigma.
        The triangle inequality and the checked coefficient bound give an
        optimum at p=0. Both independent PSD lifts can be zero.
        """
        transformed = self.norm_base + self.norm_coeff @ control
        lengths = np.linalg.norm(transformed, axis=1)
        directions = transformed / np.where(lengths > 0, lengths, 1)[:, None]
        gradient = np.einsum('ij,ijk->k', directions, self.norm_coeff) + self.linear_coeff
        value = np.sum(lengths) + self.linear_base + self.linear_coeff @ control
        return value / 100, gradient / 100

    def hessian(self, control):
        transformed = self.norm_base + self.norm_coeff @ control
        lengths = np.linalg.norm(transformed, axis=1)
        directions = transformed / np.maximum(lengths, np.finfo(float).tiny)[:, None]
        along = np.einsum('ij,ijk->ik', directions, self.norm_coeff)
        orthogonal = self.norm_coeff - directions[:, :, None] * along[:, None, :]
        weighted = orthogonal / np.sqrt(np.maximum(lengths, np.finfo(float).tiny))[:, None, None]
        flattened = weighted.reshape(-1, len(control))
        return flattened.T @ flattened / 100

    def schur_upper_bound(self, moment_q, small_q, states):
        """Certify the original block on the actual serialized decimal entries.

        Eliminate the four leading principal pivots in rational arithmetic.
        Do this for both ways of forming the column: from the stored q and
        from its defining equality. The largest Schur cost covers both.
        """
        result = []
        for matrix, vector, state in zip(moment_q.tolist(), small_q.tolist(), states.tolist()):
            exact_matrix = [[Fraction(str(entry)) for entry in row] for row in matrix]
            position, speed = map(lambda val: Fraction(str(val)), state)
            mixed_state = (position + self.exact_tau * speed, speed, position, speed)
            given_column = [mixed + Fraction(str(entry)) / 2
                            for mixed, entry in zip(mixed_state, vector)]
            implied_column = [mixed - sum(entry * mean for entry, mean in zip(row, self.exact_mu)) / 2
                              for mixed, row in zip(mixed_state, exact_matrix)]
            scores = [Fraction(0), Fraction(0)]
            columns = [given_column, implied_column]
            for idx in range(4):
                exact_matrix[idx][idx] -= 1
            for idx in range(4):
                pivot = exact_matrix[idx][idx]
                if pivot <= 0:
                    raise ArithmeticError('Nonpositive pivot in the exported Q_d - I')
                tail = range(idx + 1, 4)
                factors = [exact_matrix[row][idx] / pivot for row in tail]
                for coordinate, column in enumerate(columns):
                    scores[coordinate] += column[idx] ** 2 / pivot
                    for row, factor in zip(tail, factors):
                        column[row] -= factor * column[idx]
                for row, factor in zip(tail, factors):
                    for col in range(idx + 1, row + 1):
                        exact_matrix[row][col] -= factor * exact_matrix[col][idx]
            result.append(math.nextafter(float(max(scores)), math.inf) + 2e-11)
        return np.array(result)

    def decisions(self, control):
        control = np.append(control, self.minimum)
        states = np.empty((self.count + 1, 2))
        states[0] = self.observed
        for idx, accel in enumerate(control):
            position, speed = states[idx]
            states[idx + 1] = (position + self.step * speed + self.step**2 * accel / 2,
                               speed + self.step * accel)
        position, speed = states[:-1].T
        slacks = np.concatenate((self.red_upper[self.red] - position[self.red],
                                 self.headway_upper - (position + self.mixed[0, 1] * speed),
                                 self.speed_limit - speed))
        if np.min(slacks) < -5e-14 or np.min(control) < self.minimum or np.max(control) > self.maximum:
            raise ArithmeticError('Reconstructed trajectory violates a physical or safety bound')
        residual = 2 * states[:-1] @ self.mixed.T - self.mu
        scale = np.linalg.norm(residual @ self.factor, axis=1)
        identity = np.eye(4)
        extra = residual[:, :, None] * residual[:, None, :]
        extra /= 2 * np.where(scale > 0, scale, 1)[:, None, None]
        ridge = 2e-13
        moment_q = (1.0 + ridge) * identity + extra
        moment_small_q = -(moment_q @ self.mu)
        moment_r = self.schur_upper_bound(moment_q, moment_small_q, states[:-1])
        zero_vector = np.zeros((self.count, 4))
        zero_matrix = np.zeros((self.count, 4, 4))
        zero_scalar = np.zeros(self.count)
        objective = math.fsum(np.concatenate(((moment_q * self.q_coeff).ravel(), moment_r)))
        return float(objective), {
            'stage_offsets': self.offsets,
            'state_offsets': self.offsets + [self.offsets[-1] + 1],
            'units': {'x': ['m', 'm/s'], 'u': 'm/s^2'},
            'x': states.tolist(), 'u': control.tolist(),
            'X': np.zeros((self.count, 2, 2)).tolist(), 'U': np.zeros((self.count, 1, 1)).tolist(),
            'Q_d': moment_q.tolist(), 'q_d': moment_small_q.tolist(), 'r_d': moment_r.tolist(),
            'P_d': zero_matrix.tolist(), 'p_d': zero_vector.tolist(), 's_d': zero_scalar.tolist(),
        }


class TimeLimit(Exception):
    pass


def optimize(model, cutoff, export):
    minimum, maximum = model.minimum, model.maximum
    fallback = np.full(model.count - 1, minimum)
    fallback_lhs = model.rows @ fallback
    fallback_slack = model.upper - fallback_lhs
    if np.min(fallback_slack) < -1e-10:
        raise ValueError('Even the minimum-acceleration sequence violates an upper bound')
    best = fallback
    best_value = model.cost(best)[0]
    export(best)
    target_slack = np.where(fallback_slack > 5e-11, 1e-12, 0)
    active_rows = np.any(model.rows != 0, axis=1)
    rows = model.rows[active_rows]
    upper = model.upper[active_rows]
    bounds = [(minimum, maximum)] * len(fallback)

    def save_candidate(candidate):
        nonlocal best, best_value
        candidate = np.clip(candidate, minimum, maximum)
        trial_lhs = model.rows @ candidate
        violation = trial_lhs - model.upper + target_slack
        progress = trial_lhs - fallback_lhs
        repairable = (violation > 0) & (progress > 0)
        if np.any(repairable):
            fraction = min(1., float(np.max(violation[repairable] / progress[repairable])) + 1e-15)
            candidate = np.clip(candidate + fraction * (fallback - candidate), minimum, maximum)
        if np.max(model.rows @ candidate - model.upper) <= 1e-10:
            value = model.cost(candidate)[0]
            if value < best_value:
                best, best_value = candidate, value

    def callback(candidate):
        save_candidate(candidate)
        if time.monotonic() >= cutoff:
            raise TimeLimit

    def objective(candidate):
        if time.monotonic() >= cutoff:
            raise TimeLimit
        return model.cost(candidate)

    if time.monotonic() < cutoff:
        try:
            result = minimize(objective, best, method='SLSQP', jac=True, callback=callback,
                              bounds=bounds,
                              constraints=(LinearConstraint(rows, -np.inf, upper),),
                              options={'ftol': 1e-13, 'maxiter': 700})
            save_candidate(result.x)
        except TimeLimit:
            pass
    if time.monotonic() < cutoff:
        near_active = (upper - rows @ best) < 1e-8
        bound_active = np.minimum(best - minimum, maximum - best) < 1e-8
        normals = np.vstack((rows[near_active], np.eye(len(best))[bound_active]))
        _, singular_values, right = np.linalg.svd(normals, full_matrices=True)
        tangent = right[np.count_nonzero(singular_values > 1e-10):].T
        if normals.shape[0] == len(best) and not tangent.shape[1]:
            active_bounds = np.where(best[bound_active] - minimum < 1e-8, minimum, maximum)
            right_hand_side = np.concatenate((upper[near_active] - target_slack[active_rows][near_active],
                                              active_bounds))
            vertex = np.linalg.solve(normals, right_hand_side)
            save_candidate(vertex)
        if tangent.shape[1]:
            for _ in range(4):
                if time.monotonic() >= cutoff:
                    break
                _, gradient = model.cost(best)
                reduced_hessian = tangent.T @ model.hessian(best) @ tangent
                direction = tangent @ np.linalg.lstsq(reduced_hessian, -tangent.T @ gradient,
                                                       rcond=1e-12)[0]
                if np.linalg.norm(direction, ord=np.inf) < 1e-12:
                    break
                previous = best
                for exponent in range(10):
                    save_candidate(previous + (0.5**exponent) * direction)
                    if best is not previous:
                        break
                if best is previous:
                    break
    try:
        exported = export(best)
    except ArithmeticError:
        best = np.clip(best + 1e-11 * (fallback - best), minimum, maximum)
        exported = export(best)

    if cutoff - time.monotonic() > 0.1:
        value, gradient = model.cost(best)
        certificate = linprog(gradient, A_ub=rows, b_ub=upper, bounds=bounds, method='highs',
                              options={'time_limit': max(0.05, min(2.0, cutoff - time.monotonic()))})
        if certificate.success:
            multipliers = np.maximum(-certificate.ineqlin.marginals, 0)
            residual_gradient = gradient + rows.T @ multipliers
            linear_lower = np.minimum(residual_gradient * minimum, residual_gradient * maximum).sum()
            linear_lower -= upper @ multipliers
            lower = model.constant + 100 * (value - gradient @ best + linear_lower)
            print(f'Objective {exported:.10f}; tangent lower bound {lower:.10f}; '
                  f'gap {exported - lower:.3g}', file=sys.stderr)


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    cutoff = started + max(0, seconds - max(1, min(5, seconds // 10)))
    global np, LinearConstraint, linprog, minimize
    import numpy as np
    from scipy.optimize import LinearConstraint, linprog, minimize

    if len(sys.argv) != 3:
        raise SystemExit('usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH')
    raw = Path(sys.argv[1]).read_bytes()
    instance_hash = hashlib.sha256(raw).hexdigest()
    output = Path(sys.argv[2])
    model = Model(json.loads(raw))

    def export(control):
        objective, decisions = model.decisions(control)
        document = {'schema_version': 'benchmark.template.v1', 'problem_id': 'P0477',
                    'instance_sha256': instance_hash, 'objective': objective, 'decisions': decisions}
        temporary = output.with_name(output.name + '.tmp')
        temporary.write_text(json.dumps(document, allow_nan=False) + '\n', encoding='utf-8')
        temporary.replace(output)
        return objective

    optimize(model, cutoff, export)


if __name__ == '__main__':
    main()
