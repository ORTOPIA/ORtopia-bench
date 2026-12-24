#!/usr/bin/env python3
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from fractions import Fraction

for variable in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
                 'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import numpy as np
from scipy.sparse import csr_matrix
from scipy.stats import poisson


def numeric(data):
    return np.array([float(Fraction(item)) for item in np.ravel(data)],
                    dtype=float).reshape(np.shape(data))


class Model:
    def __init__(self, ins):
        initial = np.array(ins['initial_idle_by_type'], dtype=int)
        self.shape = tuple(initial + 1)
        self.size = math.prod(self.shape)
        self.states = np.indices(self.shape).reshape(len(initial), -1).T.copy()
        self.n_actions = len(initial) + 1
        self.n_riders = ins['rider_types']
        self.periods = numeric(ins['period_hours'])
        self.n_periods = len(self.periods)
        self.start = np.zeros(self.size)
        self.start[-1] = 1.0
        self.reward = numeric(ins['match_reward']).T.copy()
        self.available = np.column_stack((np.ones(self.size, dtype=bool), self.states > 0))[:, None, :]
        assert not np.any(numeric(ins['new_driver_rate_per_hour'])), 'Inventory lattice assumes no supply arrivals'
        self.exits = self.states * numeric(ins['exit_hazard_per_driver_hour'])
        self.strides = np.array([math.prod(self.shape[i+1:]) for i in range(len(initial))])
        self.destination = (np.arange(self.size)[:, None] - (self.states > 0) * self.strides).astype(np.int32)
        self.down = [np.ascontiguousarray(column) for column in self.destination.T]
        self.indices = np.column_stack((np.arange(self.size), self.destination)).astype(np.int32).ravel()
        self.indptr = np.arange(0, (self.size + 1) * self.n_actions, self.n_actions, dtype=np.int32)
        self.arrivals = numeric(ins['rider_rate_per_hour'])
        accept = np.asarray(ins['patience_minutes'])[None, None, :] >= np.asarray(ins['pickup_minutes']).T[:, :, None]
        self.accept = np.einsum(
            'mjk,jik->mji', numeric(ins['patience_probabilities']), accept)
        self.match = self.accept * self.arrivals[:, :, None]
        self.weighted = self.match * self.reward
        self.uniform = []
        for period, match, duration in zip(self.arrivals, self.accept, self.periods):
            rate = float(self.exits[-1].sum() + (period * match.max(axis=1)).sum() + 1.0)
            mean = rate * duration
            cutoff = int(poisson.isf(1e-15, mean)) + 2
            orders = np.arange(cutoff + 1)
            pmf = poisson.pmf(orders, mean)
            tail = poisson.sf(orders, mean) - poisson.sf(cutoff, mean)
            self.uniform.append((rate, pmf, tail))

    def onehot(self, actions):
        return np.eye(self.n_actions)[np.where(self.states.any(axis=1)[:, None], actions, 0)]

    def value_candidates(self, value, period):
        diff = value[self.destination] - value[:, None]
        gain = self.accept[period] * (self.reward + diff[:, None, :])
        return diff, np.where(self.available[:, :, 1:], gain, -1.e6)

    def hjb(self, deadline):
        """Relaxation allowing time within a period, also supplies stationary seeds."""
        fractions = (0.30, 0.50, 0.70)
        actions = np.zeros((len(fractions), self.n_periods, self.size, self.n_riders), dtype=np.int8)
        values = np.zeros(self.size)
        for period in reversed(range(self.n_periods)):
            duration = self.periods[period]
            steps = max(100, math.ceil(duration * 1000 / 10) * 10)
            stride = duration / steps
            snapshots = {round(f * steps): i for i, f in enumerate(fractions)}

            def rhs(value):
                diff, gain = self.value_candidates(value, period)
                return np.sum(self.exits * diff, axis=1) + np.sum(
                    self.arrivals[period] * np.maximum(0., gain.max(axis=-1)), axis=1)

            for step in range(1, steps + 1):
                if step % 16 == 0 and time.monotonic() >= deadline:
                    return None, None
                first = rhs(values)
                second = rhs(values + stride / 2 * first)
                third = rhs(values + stride / 2 * second)
                fourth = rhs(values + stride * third)
                values += (stride / 6) * (first + 2 * second + 2 * third + fourth)
                if step in snapshots:
                    _, gain = self.value_candidates(values, period)
                    actions[snapshots[step], period] = np.where(gain.max(axis=-1) > 0, 1 + gain.argmax(axis=-1), 0)
        return actions, float(values[-1])

    def make_transition(self, policy, period):
        rate, _, _ = self.uniform[period]
        matches = policy[:, :, 1:]
        data = np.empty((self.size, self.n_actions))
        data[:, 1:] = (self.exits + np.sum(matches * self.match[period], axis=1)) / rate
        data[:, 0] = 1.0 - data[:, 1:].sum(axis=1)
        reward = np.sum(matches * self.weighted[period], axis=(1, 2)) / rate
        transition = csr_matrix((data.ravel(), self.indices, self.indptr), shape=(self.size, self.size))
        return transition, reward

    def evaluate(self, policy, gradient=False):
        """Uniformize the continuous-time generators; differentiate the same Poisson series."""
        distribution = self.start
        history = []
        objective = 0.
        for period in range(self.n_periods):
            transition, reward = self.make_transition(policy[period], period)
            forward = transition.T.tocsr()
            _, pmf, tail = self.uniform[period]
            term = distribution
            distribution = pmf[0] * term
            occupation = tail[0] * term
            if gradient:
                path = np.empty((len(pmf) - 1, self.size))
                path[0] = term
            for order in range(1, len(pmf)):
                term = forward @ term
                distribution += pmf[order] * term
                occupation += tail[order] * term
                if gradient and order < len(path):
                    path[order] = term
            objective += float(occupation @ reward)
            if gradient:
                history.append((transition, reward, occupation, path))
        if not gradient:
            return objective

        terminal = np.zeros(self.size)
        raw = np.zeros_like(policy)
        occupancies = np.empty((self.n_periods, self.size, 1, 1))
        for period in reversed(range(self.n_periods)):
            rate, pmf, tail = self.uniform[period]
            transition, reward, occupation, path = history[period]
            backward = pmf[-1] * terminal
            increment = np.zeros((self.n_actions - 1, self.size))
            for order in reversed(range(len(path))):
                forward_mass = path[order]
                for driver, destination in enumerate(self.down):
                    increment[driver] += forward_mass * (backward[destination] - backward)
                backward = transition @ backward + pmf[order] * terminal + tail[order] * reward
            raw[period, :, :, 1:] = (occupation[:, None, None] * self.weighted[period]
                                      + increment.T[:, None, :] * self.match[period]) / rate
            occupancies[period, :, 0, 0] = occupation / rate
            terminal = backward
        return objective, raw, occupancies

    def project(self, proposal):
        """Euclidean projection onto each feasible action simplex."""
        proposal = np.where(self.available[None, :], proposal, -np.inf)
        proposal = proposal - np.max(proposal, axis=-1, keepdims=True)
        ordered = np.sort(proposal, axis=-1)[..., ::-1]
        thresholds = (np.cumsum(ordered, axis=-1) - 1) / np.arange(1, self.n_actions + 1)
        projected = np.maximum(proposal - thresholds.max(axis=-1, keepdims=True), 0)
        return projected / projected.sum(axis=-1, keepdims=True)


def solve(model, initial, deadline, record, iterations):
    policy = initial.copy()
    step = 2.
    best_gap = math.inf
    stagnation = 0
    history = []
    for iteration in range(iterations):
        if time.monotonic() > deadline:
            break
        objective, raw, occupation = model.evaluate(policy, True)
        cond_grad = raw / np.maximum(occupation, 1e-15)
        best_action = np.argmax(np.where(model.available[None, :], cond_grad, -np.inf), axis=-1)
        greedy = np.eye(model.n_actions)[best_action]
        gap = float(np.sum(raw * (greedy - policy)))
        if iteration % 30 == 0 or gap < 3e-9:
            print(f'  {iteration:4d}: {objective:.11f}, first-order residual {gap:.3g}', file=sys.stderr, flush=True)
        if gap < 3e-9:
            break
        if gap < 0.92 * best_gap:
            best_gap, stagnation = gap, 0
        else:
            stagnation += 1
        if history:
            previous, previous_grad = history[-1]
            shift = policy - previous
            grad_change = cond_grad - previous_grad
            weighted_shift = shift * occupation
            curvature = -float(np.sum(weighted_shift * grad_change))
            if curvature > 0:
                spectral = float(np.sum(weighted_shift * shift)) / curvature
                step = min(2e5, max(0.10, spectral))
            else:
                step = min(2e5, step * 1.7)
        history[:] = [(policy, cond_grad)]
        if stagnation > 125 and gap < 1e-5:
            break
        accepted = False
        for _ in range(16):
            if time.monotonic() > deadline:
                break
            proposal = model.project(policy + step * cond_grad)
            advance = proposal - policy
            prediction = float(np.sum(raw * advance))
            updated = model.evaluate(proposal)
            if updated >= objective + max(5e-13, 1e-4 * prediction):
                record(proposal, updated)
                policy = proposal
                accepted = True
                break
            step *= 0.35
        if not accepted:
            break
    return policy


def main(instance_path, output_path, start_time, seconds_left):
    source = Path(instance_path)
    raw = source.read_bytes()
    ins = json.loads(raw)
    problem_path = source.with_name('problem.md')
    template_path = source.with_name('solution_template.json')
    if not problem_path.is_file():
        problem_path = Path('/trial/problem.md')
    if not template_path.is_file():
        template_path = Path('/trial/solution_template.json')
    problem_path.read_text(encoding='utf-8')
    template = json.loads(template_path.read_text(encoding='utf-8'))
    assert template['problem_id'] == ins['problem_id']
    assert template['instance_sha256'] == hashlib.sha256(raw).hexdigest()
    model = Model(ins)
    deadline = start_time + seconds_left - min(5., max(0.8, seconds_left/10))
    out = Path(output_path)
    incumbent = None
    incumbent_value = -math.inf
    last_saved = -math.inf
    last_save_at = -math.inf

    def save():
        nonlocal last_saved, last_save_at
        rows = []
        states = model.states.tolist()
        for period, block in enumerate(incumbent):
            for inventory, probs in zip(states[1:], block[1:].tolist()):
                rows.extend([period, *inventory, rider + 1, *entry] for rider, entry in enumerate(probs))
        submission = {name: template[name] for name in ('problem_id', 'schema_version', 'instance_sha256')}
        submission['decisions'] = {'policy': rows, 'objective_value': model.evaluate(incumbent)}
        temp = out.with_name(out.name + '.tmp')
        with temp.open('w') as handle:
            json.dump(submission, handle, allow_nan=False, separators=(',', ':'))
        os.replace(temp, out)
        last_saved, last_save_at = incumbent_value, time.monotonic()

    def record(policy, objective=None):
        nonlocal incumbent, incumbent_value
        if objective is None:
            objective = model.evaluate(policy)
        if objective > incumbent_value:
            incumbent, incumbent_value = policy, objective
            now = time.monotonic()
            if now - last_save_at > 12. and (objective > last_saved + 1e-6):
                save()
        return objective

    immediate_gain = np.where(model.available[None, :, :, 1:], model.weighted[:, None, :, :], -1.)
    record(model.onehot(1 + immediate_gain.argmax(axis=-1)))
    snapshots, bound = model.hjb(deadline)
    if snapshots is not None and time.monotonic() < deadline:
        print(f'Time-dependent HJB relaxation (numerical): {bound:.10f}', file=sys.stderr, flush=True)
        frozen = [model.onehot(actions) for actions in snapshots]
        seeds = []
        for first in range(len(frozen)):
            for last in range(len(frozen)):
                seed = np.stack((frozen[first][0], frozen[last][1]))
                seeds.append((record(seed), first, last, seed))
        seeds.sort(reverse=True, key=lambda item: item[0])
        print(f'Best initial policy: {incumbent_value:.10f}', file=sys.stderr, flush=True)
        save()
        improved = solve(model, incumbent, min(deadline, time.monotonic() + 0.56 * max(0, deadline-time.monotonic())), record, 620)
        if time.monotonic() + 5. < deadline:
            _, raw_grad, occupation = model.evaluate(improved, True)
            direction = raw_grad / np.maximum(occupation, 1.e-15)
            random = np.random.default_rng(7219)
            for trial in range(5):
                now = time.monotonic()
                if now + 5. >= deadline:
                    break
                if trial < 3:
                    alternative = seeds[min(trial + 1, len(seeds)-1)][3]
                    seed = model.project(0.45 * alternative + 0.55 * incumbent)
                else:
                    perturbation = random.standard_normal(incumbent.shape)
                    seed = model.project(incumbent + (0.10 if trial == 3 else 0.35) * perturbation + 0.4 * np.clip(direction, -3., 3.))
                solve(model, seed, min(deadline, now + (deadline - now)/(6 - trial)), record, 320)
        solve(model, incumbent, deadline, record, 750)
    if incumbent_value != last_saved:
        save()
    print(f'Exported expected reward: {incumbent_value:.12f}', file=sys.stderr, flush=True)


if __name__ == '__main__':
    start_time = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    if len(sys.argv) != 3:
        raise SystemExit('usage: solver.py INSTANCE_PATH OUTPUT_PATH')
    main(sys.argv[1], sys.argv[2], start_time, seconds)
