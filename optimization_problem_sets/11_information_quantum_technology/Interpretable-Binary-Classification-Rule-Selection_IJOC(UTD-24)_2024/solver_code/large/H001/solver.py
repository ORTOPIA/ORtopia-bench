import os
import time

START = time.monotonic()
for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import base64
import io
import itertools
import json
from pathlib import Path
import sys

import numpy as np


class Domain:
    def __init__(self, features, search):
        self.features = tuple(sorted(map(int, features)))
        self.index = {feature: index for index, feature in enumerate(self.features)}
        self.size = 1 << len(self.features)
        self.width = min(search.width, len(self.features))
        if self.size <= (1 << 21):
            self.missing = np.zeros(search.n, dtype=np.int32)
            for index, feature in enumerate(self.features):
                self.missing[search.absent[feature]] |= 1 << index
            cache_key = (len(self.features), self.width)
            candidates = search.domain_masks.get(cache_key)
            if candidates is None:
                candidates = np.fromiter(
                    (sum(combination) for width in range(self.width + 1)
                     for combination in itertools.combinations((1 << j for j in range(len(self.features))), width)),
                    np.int32,
                )
                search.domain_masks[cache_key] = candidates
            self.candidates = candidates

    def mask(self, clause):
        if not all(feature in self.index for feature in clause):
            return None
        return sum(1 << self.index[feature] for feature in clause)

    def clause(self, mask):
        return tuple(feature for index, feature in enumerate(self.features) if mask & (1 << index))

    def gains(self, active, weights):
        table = np.bincount(self.missing[active], weights=weights[active], minlength=self.size)
        step = 1
        while step < self.size:
            view = table.reshape(-1, step * 2)
            view[:, step:] += view[:, :step]
            step *= 2
        return table[::-1]


class Search:
    def __init__(self, instance, inpath, outpath, deadline):
        self.output = Path(outpath)
        self.deadline = deadline
        self.count = int(instance['clauses'])
        self.width = int(instance['max_width'])
        self.features = int(instance['features'])
        with np.load(Path(inpath).parent / instance['data_file'], allow_pickle=False) as data:
            self.original_missing = data['missing']
            self.labels = data['label'].astype(bool)
            self.weight = data['weight'].astype(np.float64)
        self.missing = self.original_missing
        self.n = self.labels.size
        self.weights = np.where(self.labels, self.weight, -self.weight)
        self.base = self.weight[~self.labels].sum()
        self.best_score = -np.inf
        self.best = None
        self.rng = np.random.default_rng(int(instance.get('seed', 97)))
        self.domain_masks = {}
        self.history = {}
        self.absent = np.zeros((self.features, self.n), dtype=np.bool_)
        valid = (self.missing >= 0) & (self.missing < self.features)
        row, col = np.nonzero(valid)
        self.absent[self.missing[row, col], row] = True
        self.valid = valid.all()
        self.flat_missing = self.missing if self.valid else np.where(valid, self.missing, self.features)
        self.ranking = np.argsort(self.excluded(np.ones(self.n, dtype=bool)))
        self.all_rows = np.ones(self.n, dtype=bool)
        self.domains = {}

    def alive(self):
        return time.monotonic() < self.deadline

    def excluded(self, active):
        return np.bincount(self.flat_missing[active].ravel(),
                           weights=np.repeat(self.weights[active], self.missing.shape[1]),
                           minlength=self.features)[:self.features]

    def firing(self, rule):
        survives = np.ones(self.n, dtype=bool)
        for feature in rule:
            survives &= ~self.absent[feature]
        return survives

    def get_domain(self, features):
        key = tuple(sorted(map(int, features)))
        if key not in self.domains:
            if len(self.domains) >= 14:
                del self.domains[next(iter(self.domains))]
            self.domains[key] = Domain(key, self)
        return self.domains[key]

    def export(self, clauses, pred, score):
        filled = list(clauses)
        while len(filled) < self.count:
            filled.append(filled[0] if filled else ())
        rule_array = np.zeros((self.count, self.features), dtype=bool)
        for idx, rule in enumerate(filled):
            rule_array[idx, list(rule)] = True
        archive = io.BytesIO()
        np.savez_compressed(archive, rules=rule_array, prediction=np.packbits(pred, bitorder='big'))
        content = dict(npz_base64=base64.b64encode(archive.getvalue()).decode('ascii'), objective=score)
        temporary = self.output.with_name(self.output.name + '.tmp')
        with temporary.open('w') as file:
            json.dump(content, file, separators=(',', ':'))
        os.replace(temporary, self.output)

    def record(self, clauses, fire):
        if not clauses:
            return
        pred = np.logical_or.reduce(fire, axis=0)
        score = float(self.weight[pred == self.labels].sum())
        key = tuple(sorted(clauses))
        self.history[key] = score
        if len(self.history) > 70:
            del self.history[min(self.history, key=self.history.get)]
        if score > self.best_score + 1e-7:
            self.best_score = score
            self.best = tuple(clauses)
            self.export(clauses, pred, score)
            print(f'{time.monotonic()-START:7.2f}s  {score:.9f}  {self.best}', flush=True)

    def choose(self, domain, active, temperature=0):
        gain = domain.gains(active, self.weights)[domain.candidates]
        if temperature:
            gain += temperature * self.rng.gumbel(size=gain.size)
        return domain.clause(int(domain.candidates[gain.argmax()]))

    def greedy(self, domain, previous=(), temperature=0):
        clauses = list(previous)
        fire = [self.firing(rule) for rule in clauses]
        active = self.all_rows.copy()
        for firing in fire:
            active &= ~firing
        while len(clauses) < self.count and (self.alive() or not clauses):
            clause = self.choose(domain, active, temperature)
            firing = self.firing(clause)
            clauses.append(clause)
            fire.append(firing)
            active &= ~firing
            if temperature == 0:
                self.record(clauses, fire)
        if clauses:
            self.record(clauses, fire)
        return clauses

    def polish(self, domain, clauses, passes=6, randomize=True):
        clauses = list(clauses)
        fire = np.array([self.firing(rule) for rule in clauses])
        counts = fire.sum(axis=0, dtype=np.int16)
        for _ in range(passes):
            changed = False
            order = self.rng.permutation(len(clauses)) if randomize else range(len(clauses))
            for idx in order:
                if not self.alive():
                    break
                counts -= fire[idx]
                active = counts == 0
                new = self.choose(domain, active)
                if new != clauses[idx]:
                    new_fire = self.firing(new)
                    gain = self.weights[active & new_fire].sum() - self.weights[active & fire[idx]].sum()
                    if gain > 1e-7:
                        clauses[idx], fire[idx] = new, new_fire
                        changed = True
                counts += fire[idx]
            self.record(clauses, fire)
            if not changed or not self.alive():
                break
        return clauses

    def best_swap(self, rule, active):
        if not rule:
            old_gain = self.weights[active].sum()
            change = self.excluded(active)
            best = int(change.argmin())
            return (best,) if self.width and change[best] < -1e-8 else rule
        rows = np.flatnonzero(active)
        cover = self.absent[np.array(rule)[:, None], rows]
        ncover = cover.sum(axis=0)
        allowed = ncover <= 1
        rows, cover, ncover = rows[allowed], cover[:, allowed], ncover[allowed]
        group = np.where(ncover == 0, 0, cover.argmax(axis=0) + 1)
        weights = self.weights[rows]
        totals = np.bincount(group, weights=weights, minlength=len(rule)+1)
        stride = self.features + int(not self.valid)
        excluded = np.bincount((self.flat_missing[rows] + (group * stride)[:, None]).ravel(),
                               weights=np.repeat(weights, self.missing.shape[1]),
                               minlength=(len(rule) + 1) * stride).reshape(-1, stride)[:, :self.features]
        best_rule, best_delta = rule, 1e-7
        for index, removed in enumerate(rule, 1):
            change = totals[index] - (excluded[0] + excluded[index])
            change[list(rule)] = -np.inf
            added = int(change.argmax())
            if change[added] > best_delta:
                best_delta = change[added]
                best_rule = tuple(sorted((set(rule) - {removed}) | {added}))
            if totals[index] > best_delta:
                best_delta = totals[index]
                best_rule = tuple(feature for feature in rule if feature != removed)
        if len(rule) < self.width:
            added = int(excluded[0].argmin())
            if -excluded[0, added] > best_delta and added not in rule:
                best_rule = tuple(sorted((*rule, added)))
        return best_rule

    def swap_polish(self, clauses, passes=4):
        clauses = list(clauses)
        fire = np.array([self.firing(rule) for rule in clauses])
        counts = fire.sum(axis=0, dtype=np.int16)
        for _ in range(passes):
            changed = False
            for idx in self.rng.permutation(len(clauses)):
                if not self.alive():
                    break
                counts -= fire[idx]
                active = counts == 0
                new = self.best_swap(clauses[idx], active)
                if new != clauses[idx]:
                    new_fire = self.firing(new)
                    if self.weights[active & new_fire].sum() > self.weights[active & fire[idx]].sum() + 1e-7:
                        clauses[idx], fire[idx] = new, new_fire
                        changed = True
                counts += fire[idx]
            self.record(clauses, fire)
            if not changed or not self.alive():
                break
        return clauses

    @staticmethod
    def top(candidates, score, limit):
        if len(score) <= limit:
            return candidates
        return candidates[np.argpartition(score, -limit)[-limit:]]

    def best_pair(self, domain, table, old_one, old_two, effort):
        candidates = domain.candidates
        vals = table[candidates]
        best = table[old_one] + table[old_two] - table[old_one | old_two]
        pair = (old_one, old_two)
        near_left = vals - table[candidates | old_two]
        near_right = vals - table[candidates | old_one]
        pool = np.unique(np.concatenate((
            self.top(candidates, vals, effort),
            self.top(candidates, near_left, effort),
            self.top(candidates, near_right, effort),
            np.array(pair, dtype=np.int32),
        )))
        if effort > 300:
            focus = self.top(candidates, vals, 10)
            extra = [self.top(candidates, vals - table[candidates | mask], effort//20) for mask in focus]
            pool = np.unique(np.concatenate((pool, *extra)))
        pool_scores = table[pool]
        if candidates.size * pool.size <= 9_000_000:
            ends, end_scores = candidates, vals
        else:
            ends, end_scores = pool, pool_scores
        for start in range(0, pool.size, max(1, min(128, 1_800_000 // ends.size))):
            size = max(1, min(128, 1_800_000 // ends.size))
            here = pool[start:start+size]
            scores = pool_scores[start:start+size, None] + end_scores[None, :] - table[here[:, None] | ends[None, :]]
            arg = scores.argmax()
            if scores.flat[arg] > best + 1e-8:
                best = scores.flat[arg]
                pair = int(here[arg // ends.size]), int(ends[arg % ends.size])
        for _ in range(12):
            changed = False
            one, two = pair
            for reverse in (False, True):
                fixed = one if reverse else two
                opt = vals + table[fixed] - table[candidates | fixed]
                arg = opt.argmax()
                if opt[arg] > best + 1e-8:
                    best = opt[arg]
                    if reverse:
                        two = int(candidates[arg])
                    else:
                        one = int(candidates[arg])
                    changed = True
            pair = one, two
            if not changed:
                break
        return pair

    def pair_polish(self, domain, clauses, effort=120, max_pairs=None):
        if len(clauses) < 2:
            return clauses
        clauses = list(clauses)
        masks = [domain.mask(rule) for rule in clauses]
        fire = np.array([self.firing(rule) for rule in clauses])
        counts = fire.sum(axis=0, dtype=np.int16)
        pairs = [(left, right) for left in range(len(clauses)) for right in range(left)
                 if masks[left] is not None and masks[right] is not None]
        for index in self.rng.permutation(len(pairs))[:max_pairs]:
            if not self.alive():
                break
            left, right = pairs[index]
            counts -= fire[left]
            counts -= fire[right]
            active = counts == 0
            table = domain.gains(active, self.weights)
            one, two = self.best_pair(domain, table, masks[left], masks[right], effort)
            old = masks[left], masks[right]
            if set((one, two)) != set(old):
                gain = (table[one] + table[two] - table[one | two]
                        - table[old[0]] - table[old[1]] + table[old[0] | old[1]])
                if gain > 1e-7:
                    for pos, mask in ((left, one), (right, two)):
                        masks[pos] = mask
                        clauses[pos] = domain.clause(mask)
                        fire[pos] = self.firing(clauses[pos])
                    self.record(clauses, fire)
            counts += fire[left]
            counts += fire[right]
        return clauses

    def global_seeds(self, domain):
        table = domain.gains(self.all_rows, self.weights)
        candidates = domain.candidates
        vals = table[candidates]
        singleton = self.top(candidates, vals, 180)
        chosen = []
        best_pair, best_gain = None, -np.inf
        block_size = max(1, min(180, 1_800_000 // len(candidates)))
        for begin in range(0, len(candidates), block_size):
            if not self.alive():
                break
            left = candidates[begin:begin + block_size]
            scores = table[left, None] + vals[None, :] - table[left[:, None] | candidates[None, :]]
            right_index = scores.argmax(axis=1)
            value = scores[np.arange(len(left)), right_index]
            best_index = int(value.argmax())
            if value[best_index] > best_gain + 1e-8:
                best_gain = value[best_index]
                best_pair = int(left[best_index]), int(candidates[right_index[best_index]])
            selected = np.argsort(value)[-8:]
            chosen.extend((float(value[idx]), int(left[idx]), int(candidates[right_index[idx]])) for idx in selected)
        if best_pair is None:
            return []
        seeds = []
        if self.count >= 2:
            pair = [domain.clause(mask) for mask in best_pair]
            self.record(pair, [self.firing(rule) for rule in pair])
            seeds.append(pair)
        if self.count < 3 or not self.alive():
            return seeds
        used_pairs = {tuple(sorted(best_pair))}
        best_triple = None
        triple_gain = best_gain
        pair_list = [best_pair]
        for _, left, right in sorted(chosen, reverse=True):
            key = tuple(sorted((left, right)))
            if key not in used_pairs:
                used_pairs.add(key)
                pair_list.append(key)
                if len(pair_list) >= 240:
                    break
        for left, right in pair_list:
            if not self.alive():
                break
            both = left | right
            value = table[left] + table[right] - table[both]
            score = vals - table[candidates | left] - table[candidates | right] + table[candidates | both]
            index = int(score.argmax())
            if value + score[index] > triple_gain + 1e-8:
                triple_gain = value + score[index]
                best_triple = (left, right, int(candidates[index]))
        promising = np.unique(np.concatenate((singleton, np.array(pair_list, dtype=np.int32).ravel())))
        for index, first in enumerate(promising):
            if not self.alive():
                break
            rest = promising[index:]
            with_first = first | rest
            conditional = table[rest] - table[with_first]
            pair_unions = rest[:, None] | rest[None, :]
            score = (table[first] + conditional[:, None] + conditional[None, :]
                     - table[pair_unions] + table[pair_unions | first])
            best_index = int(score.argmax())
            if score.flat[best_index] > triple_gain + 1e-8:
                triple_gain = score.flat[best_index]
                best_triple = int(first), int(rest[best_index // len(rest)]), int(rest[best_index % len(rest)])
        if best_triple is not None:
            triple = [domain.clause(mask) for mask in best_triple]
            self.record(triple, [self.firing(rule) for rule in triple])
            seeds.insert(0, triple)
        return seeds

    def adapted_domain(self, clauses, domain_size, varied):
        used = set(itertools.chain.from_iterable(clauses))
        if len(used) > domain_size:
            return self.get_domain(self.ranking[:domain_size])
        remaining = [int(feature) for feature in self.ranking if feature not in used]
        room = domain_size - len(used)
        extra = remaining[:room]
        if varied and room:
            row_count = np.array([self.firing(rule) for rule in clauses]).sum(axis=0)
            priorities = self.excluded(row_count <= 1)
            priorities += self.rng.normal(0, 240, self.features)
            extra = [int(feature) for feature in np.argsort(priorities) if feature not in used][:room]
        return self.get_domain(used.union(extra))

    def run(self):
        self.record([()], [self.all_rows])
        if self.count == 0 or not self.alive():
            return
        core_size = min(18, self.features)
        core = self.get_domain(self.ranking[:core_size])
        clauses = self.greedy(core)
        if len(clauses) != self.count:
            return
        clauses = self.polish(core, clauses, randomize=False)
        clauses = self.swap_polish(clauses)
        if self.alive():
            domain = self.adapted_domain(clauses, core_size, False)
            clauses = self.pair_polish(domain, clauses, 160)
            self.swap_polish(self.polish(domain, clauses))
        if self.count >= 2 and self.alive():
            exhaust = self.get_domain(self.ranking[:min(17, self.features)])
            for seed in self.global_seeds(exhaust):
                if not self.alive():
                    break
                trial = self.greedy(core, seed)
                self.swap_polish(self.polish(core, trial))
        iteration = 0
        while self.alive():
            iteration += 1
            best = self.best
            if len(best) != self.count:
                best = tuple(best) + (best[0],)*(self.count-len(best))
            if iteration % 5 == 4:
                pool = sorted((key for key in self.history if len(key) == self.count),
                              key=self.history.get, reverse=True)[:20]
                parent = pool[int(self.rng.integers(len(pool)))] if pool else best
            else:
                parent = best
            size = min((20 if iteration % 5 in (0, 1) else 18), self.features)
            domain = self.adapted_domain(parent, size, iteration % 3 == 0)
            if iteration % 7 == 0:
                seed = ()
            elif iteration % 7 == 1:
                seed = parent
            else:
                keep = max(0, self.count - int(self.rng.integers(2, min(self.count, 5) + 1))) if self.count >= 2 else 0
                seed = [parent[index] for index in self.rng.choice(self.count, keep, replace=False)]
            temperature = float(self.rng.choice((12, 25, 45, 70, 110, 175)))
            trial = self.greedy(domain, seed, temperature)
            if len(trial) != self.count:
                break
            trial = self.polish(domain, trial, 6)
            if iteration % 3 == 0:
                trial = self.swap_polish(trial, 3)
                domain = self.adapted_domain(trial, size, True)
            trial = self.pair_polish(domain, trial, 320 if iteration % 7 == 1 else 135,
                                     None if iteration % 4 == 1 else 10)
            self.swap_polish(self.polish(domain, trial, 5), 3)


def main():
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT']) if 'ORTOPIA_SECONDS_LEFT' in os.environ else 60
    inpath, outpath = sys.argv[1:]
    with open(inpath) as file:
        instance = json.load(file)
    reserve = min(12, max(1, seconds * 0.025))
    search = Search(instance, inpath, outpath, START + max(0.2, seconds - reserve))
    search.run()


if __name__ == '__main__':
    main()
