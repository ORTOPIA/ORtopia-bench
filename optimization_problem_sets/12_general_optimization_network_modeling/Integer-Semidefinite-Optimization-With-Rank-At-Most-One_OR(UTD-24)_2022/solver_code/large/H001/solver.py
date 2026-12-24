import os
import time

started = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = started + max(0, seconds - min(60, max(3, seconds * .06)))
for setting in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[setting] = '1'

import base64
import io
import json
import sys
from pathlib import Path
import gurobipy as gp
import numpy as np


class Search:
    def __init__(self, path, output):
        spec = json.loads(path.read_text())
        self.size = spec['order']
        self.random = np.random.default_rng(spec['seed'])
        self.output = output
        with np.load(path.parent / spec['data_file'], allow_pickle=False) as data:
            groups = data['group'].astype(int)
            self.bond = data['bond']
        self.pairs = np.triu_indices(self.size, 1)
        matrix = np.zeros((self.size, self.size))
        matrix[self.pairs] = self.bond
        self.cost = matrix + matrix.T
        groups[:, 1] += groups[:, 0].max() + 1
        incidence = np.zeros((groups.max() + 1, self.size))
        incidence[groups, np.arange(self.size)[:, None]] = 1
        self.incidence = incidence
        self.penalty = incidence.T @ incidence
        np.fill_diagonal(self.penalty, 0)
        self.env = gp.Env(empty=True)
        self.env.setParam('OutputFlag', 0)
        self.env.start()
        model = gp.Model(env=self.env)
        model.Params.Threads = 1
        model.Params.Method = 0
        model.Params.Presolve = 0
        self.edges = model.addMVar(self.size, ub=1)
        model.addConstr(incidence @ self.edges == incidence.sum(axis=1) / 2)
        self.model = model
        self.pool = []
        self.best = np.inf

    def project(self, field):
        self.edges.Obj = field
        self.model.optimize()
        assert self.model.Status == gp.GRB.OPTIMAL
        return 2 * np.rint(self.edges.X) - 1

    def record(self, spins, score):
        if score >= self.best - 1e-8:
            return
        assert np.all(self.incidence @ spins == 0)
        assert np.all(abs(spins) == 1)
        bits = spins > 0
        left, right = self.pairs
        disagreement = bits[left] ^ bits[right]
        exact = float(self.bond @ (1.0 - 2.0 * disagreement))
        assert abs(score - exact) < 1e-6
        stream = io.BytesIO()
        np.savez_compressed(stream, bits=np.packbits(bits, bitorder='big'),
                            disagreement=np.packbits(disagreement, bitorder='big'))
        result = {'objective': exact, 'npz_base64': base64.b64encode(stream.getvalue()).decode()}
        temporary = self.output.with_name(self.output.name + '.tmp')
        temporary.write_text(json.dumps(result))
        temporary.replace(self.output)
        self.best = exact
        print(round(time.monotonic() - started, 2), exact, flush=True)

    def polish(self, spins, trials):
        field = self.cost @ spins
        score = spins @ field / 2
        for step in range(trials):
            if time.monotonic() >= deadline:
                break
            noise = 0 if step == 0 else self.random.uniform(1.5, 6)
            candidate = self.project(field + self.random.normal(0, noise, self.size))
            changed = np.flatnonzero(candidate != spins)
            if not changed.size:
                continue
            update = 2 * candidate[changed] @ self.cost[changed]
            delta = candidate[changed] @ (2 * field[changed] + update[changed])
            if delta < -1e-7:
                spins = candidate
                score += delta
                field += update
        self.record(spins, score)
        for index, (value, other) in enumerate(self.pool):
            if abs(other @ spins) > .85 * self.size:
                if value <= score:
                    return
                self.pool.pop(index)
                break
        self.pool.append((score, spins))
        self.pool.sort(key=lambda entry: entry[0])
        del self.pool[32:]

    def tabu(self, spins, weight, steps, tenure):
        matrix = self.cost + weight * self.penalty
        field = matrix @ spins
        energy = spins @ field / 2
        forbidden = np.zeros(self.size, dtype=int)
        durations = self.random.integers(tenure, 2 * tenure, steps)
        best = energy
        saved = spins.copy()
        for step in range(steps):
            gains = spins * field
            gains[forbidden > step] = -np.inf
            vertex = gains.argmax()
            energy -= 2 * gains[vertex]
            spins[vertex] *= -1
            field += (2 * spins[vertex]) * matrix[vertex]
            forbidden[vertex] = step + durations[step]
            if energy < best:
                saved = spins.copy()
                best = energy
            if step % 1000 == 999:
                if time.monotonic() >= deadline:
                    break
                repaired = self.project(self.cost @ saved)
                self.polish(repaired, 3)
        return saved

    def anneal(self, spins, hot, sweeps):
        matrix = self.cost + 1.8 * self.penalty
        field = matrix @ spins
        for temperature in np.linspace(hot, 1.2, sweeps):
            if time.monotonic() >= deadline:
                break
            limits = self.random.exponential(.5 * temperature, self.size)
            for vertex in self.random.permutation(self.size):
                if spins[vertex] * field[vertex] > -limits[vertex]:
                    spins[vertex] *= -1
                    field += (2 * spins[vertex]) * matrix[vertex]
        return spins

    def run(self):
        random = self.random
        values, vectors = np.linalg.eigh(self.cost)
        first = self.project(vectors[:, 0])
        self.polish(first, 12)
        iteration = 0
        while time.monotonic() < deadline:
            fresh = iteration % 5 == 0 or len(self.pool) < 4
            if fresh:
                count = int(random.integers(3, 24))
                spins = self.project(vectors[:, :count] @ random.normal(size=count))
            else:
                index = int(random.random() ** 2.7 * len(self.pool))
                spins = self.pool[index][1].copy()
                if random.random() < .4:
                    donor = self.pool[int(random.integers(len(self.pool)))][1]
                    if spins @ donor < 0:
                        donor = -donor
                    mask = random.random(self.size) < random.uniform(.15, .55)
                    spins[mask] = donor[mask]
                else:
                    spins[random.random(self.size) < random.uniform(.005, .09)] *= -1
            if iteration % 3 == 0:
                spins = self.anneal(spins, 17 if fresh else random.uniform(6, 13),
                                     int(random.integers(110, 360)))
            spins = self.tabu(spins, random.uniform(1.4, 3.2), 6500, int(random.integers(24, 105)))
            if time.monotonic() >= deadline:
                break
            spins = self.tabu(spins, random.uniform(3.5, 6), 2600, int(random.integers(9, 34)))
            self.polish(self.project(self.cost @ spins), 30)
            iteration += 1


if __name__ == '__main__':
    Search(Path(sys.argv[1]), Path(sys.argv[2])).run()
