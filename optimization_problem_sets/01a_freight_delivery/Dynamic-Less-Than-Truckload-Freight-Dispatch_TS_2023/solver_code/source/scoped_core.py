import argparse
import json
import re
from collections import deque
from fractions import Fraction as F


def require(ok, message):
    if not ok:
        raise ValueError(message)


def integer(x, low, high):
    require(type(x) is int and low <= x <= high, 'integer outside supported range')
    return x


def array(x, low, high):
    require(type(x) is list and low <= len(x) <= high, 'invalid array size')
    return x


def rational(x):
    require(type(x) is int or (type(x) is str and len(x) <= 32 and re.fullmatch(r'[+-]?[0-9]+(?:/[1-9][0-9]*)?', x)), 'invalid rational')
    v = F(x)
    require(abs(v.numerator) <= 1000 and v.denominator <= 1000, 'rational outside budget')
    return v


def unique_keys(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, 'duplicate JSON key')
        result[k] = v
    return result


def distances(n, period, moves):
    lengths = [[None] * n for _ in range(n)]
    predecessors = {(q, i): [] for q in range(period) for i in range(n)}
    capacities = {}
    for q in range(period):
        for i in range(n):
            lengths[i][i] = F(0)
            predecessors[(q + 1) % period, i].append((q, i))
    for row in array(moves, 1, period * n * (n - 1)):
        q, i, j, cap, length = array(row, 5, 5)
        integer(q, 0, period - 1)
        integer(i, 0, n - 1)
        integer(j, 0, n - 1)
        integer(cap, 1, 16)
        length = rational(length)
        require(i != j and length > 0 and (q, i, j) not in capacities, 'invalid scheduled movement')
        require(lengths[i][j] in (None, length), 'conflicting flat lengths')
        lengths[i][j] = length
        capacities[q, i, j] = cap
        predecessors[(q + 1) % period, j].append((q, i))
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if lengths[i][k] is not None and lengths[k][j] is not None:
                    v = lengths[i][k] + lengths[k][j]
                    if lengths[i][j] is None or v < lengths[i][j]:
                        lengths[i][j] = v
    travel = {}
    for d in range(n):
        queue = deque((q, d) for q in range(period))
        steps = {node: 0 for node in queue}
        while queue:
            node = queue.popleft()
            for prev in predecessors[node]:
                if prev not in steps:
                    steps[prev] = steps[node] + 1
                    queue.append(prev)
        require(len(steps) == n * period, 'unreachable destination in scheduled graph')
        for (q, i), h in steps.items():
            travel[q, i, d] = h
    return capacities, lengths, travel


def read_plans(data, n, period, capacities):
    choices = {}
    for row in array(data['options'], n * (n - 1), n * (n - 1)):
        i, d, j, k = array(row, 4, 4)
        for v in row:
            integer(v, 0, n - 1)
        require(i != d and len({i, j, k}) == 3 and (i, d) not in choices, 'invalid next-terminal pair')
        choices[i, d] = (j, k)
    plans = []
    for q, catalog in enumerate(array(data['plans'], period, period)):
        day = []
        seen = set()
        for plan_id, pattern in enumerate(array(catalog, 1, 256)):
            entries = {}
            loads = {}
            for row in array(pattern, 0, 2 * n * (n - 1) * period):
                i, j, d, l, qty = array(row, 5, 5)
                for v in (i, j, d):
                    integer(v, 0, n - 1)
                integer(l, 0, period - 1)
                integer(qty, 1, 16)
                require((q, i, j) in capacities and j in choices.get((i, d), ()), 'movement outside schedule or options')
                key = (i, j, d, l)
                require(key not in entries, 'duplicate movement coordinate')
                entries[key] = qty
                loads[i, j] = loads.get((i, j), 0) + qty
            signature = tuple(sorted(entries.items()))
            require(signature not in seen, 'duplicate plan')
            seen.add(signature)
            if all(load <= capacities[q, i, j] for (i, j), load in loads.items()):
                day.append((plan_id, signature))
        require(() in seen, 'missing all-hold pattern')
        plans.append(day)
    return plans


def read_laws(raw, n, period, coords, index):
    laws = []
    release = {}
    for q, outcomes in enumerate(array(raw, period, period)):
        day = {}
        for outcome in array(outcomes, 1, 4):
            probability, freight = array(outcome, 2, 2)
            probability = rational(probability)
            require(probability > 0, 'nonpositive support mass')
            inventory = [0] * len(coords)
            for row in array(freight, 0, 4):
                i, d, l, qty = array(row, 4, 4)
                integer(i, 0, n - 1)
                integer(d, 0, n - 1)
                integer(l, 0, period - 1)
                integer(qty, 1, 4)
                require((i, d, l) in index and not inventory[index[i, d, l]], 'invalid demand coordinate')
                require(release.setdefault((d, l), q) == q, 'multiple release days for one destination and due label')
                inventory[index[i, d, l]] = qty
            key = tuple(inventory)
            require(sum(key) <= 4 and key not in day, 'oversized or duplicate demand outcome')
            day[key] = probability
        require(sum(day.values()) == 1, 'daily mass differs from one')
        laws.append(day)
    return laws, release


def close_states(period, coords, index, plans, laws, release, travel, lengths, p, beta, late_cost, out_cost):
    states = []
    ids = {}
    actions = []

    def intern(q, inventory):
        key = (q, inventory)
        if key not in ids:
            require(len(states) < 128, 'all-action closure exceeds 128 states')
            ids[key] = len(states)
            states.append(key)
        return ids[key]

    initial = [(intern(0, inv), prob) for inv, prob in laws[0].items()]
    while len(actions) < len(states):
        q, inventory = states[len(actions)]
        following = (q + 1) % period
        feasible = []
        for plan_id, movements in plans[q]:
            held = list(inventory)
            received = []
            for (i, j, d, l), qty in movements:
                held[index[i, d, l]] -= qty
                received.append((j, d, l, qty))
            if min(held) < 0:
                continue
            for (i, d, l), qty in zip(coords, held):
                if qty:
                    received.append((i, d, l, qty))
            carry = [0] * len(coords)
            reward = F(0)
            for j, d, l, qty in received:
                e = release[d, l]
                age = (q - e) % period
                due = (l - e) % period
                if j == d:
                    reward += qty * (beta - late_cost * max(0, age - due))
                elif age + travel[following, j, d] - due >= p:
                    reward -= qty * out_cost * lengths[j][d]
                else:
                    require(age + 1 < period, 'reachable action carries freight into its next release')
                    carry[index[j, d, l]] += qty
            successors = {}
            for arrival, prob in laws[following].items():
                inventory_next = tuple(a + b for a, b in zip(carry, arrival))
                target = intern(following, inventory_next)
                successors[target] = successors.get(target, F(0)) + prob
            feasible.append((plan_id, reward, successors))
        require(feasible, 'empty action set')
        actions.append(feasible)
    return states, actions, initial


def evaluate(actions, policy, gamma):
    n = len(actions)
    matrix = [[F(0) for _ in range(n + 1)] for _ in range(n)]
    for s, row in enumerate(matrix):
        _, reward, successors = actions[s][policy[s]]
        row[s] = F(1)
        row[n] = reward
        for j, prob in successors.items():
            row[j] -= gamma * prob
    for k in range(n):
        pivot = next(i for i in range(k, n) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        scale = matrix[k][k]
        matrix[k] = [v / scale for v in matrix[k]]
        for i, row in enumerate(matrix):
            if i != k and row[k]:
                factor = row[k]
                matrix[i] = [a - factor * b for a, b in zip(row, matrix[k])]
    return [row[-1] for row in matrix]


def optimize(actions, gamma):
    policy = [0] * len(actions)
    while True:
        values = evaluate(actions, policy, gamma)
        slacks = []
        changed = False
        for s, row in enumerate(actions):
            scores = [reward + gamma * sum(prob * values[j] for j, prob in succ.items()) for _, reward, succ in row]
            gaps = [values[s] - score for score in scores]
            require(gaps[policy[s]] == 0, 'policy equality failed')
            slacks.append(gaps)
            best = max(scores)
            if scores[policy[s]] < best:
                policy[s] = scores.index(best)
                changed = True
        if not changed:
            require(all(min(gaps) >= 0 for gaps in slacks), 'Bellman inequality failed')
            return policy, values, slacks


def solve(data):
    if data == {'mode': 'locked'}:
        return {'status': 'source_blocked', 'missing': ['diagonal_inventory', 'nonarc_support', 'due_occurrence_and_indicators', 'complete_Y', 'distance_and_joint_law_inputs']}
    keys = 'mode n T moves options plans demand gamma p beta c_late c_out'.split()
    require(type(data) is dict and set(data) == set(keys) and data['mode'] == 'explicit_completion_v1', 'expected locked mode or complete conditional instance')
    n = integer(data['n'], 3, 5)
    period = integer(data['T'], 1, 4)
    gamma = rational(data['gamma'])
    p = integer(data['p'], 1, 1000)
    beta, late_cost, out_cost = [rational(data[k]) for k in ('beta', 'c_late', 'c_out')]
    require(0 < gamma < 1 and min(beta, late_cost, out_cost) >= 0, 'invalid discount or economics')
    coords = [(i, d, l) for i in range(n) for d in range(n) if i != d for l in range(period)]
    index = {coord: k for k, coord in enumerate(coords)}
    capacities, lengths, travel = distances(n, period, data['moves'])
    plans = read_plans(data, n, period, capacities)
    laws, release = read_laws(data['demand'], n, period, coords, index)
    states, actions, initial = close_states(period, coords, index, plans, laws, release, travel, lengths, p, beta, late_cost, out_cost)
    policy, values, slacks = optimize(actions, gamma)
    result = []
    for s, (q, inv) in enumerate(states):
        rows = []
        for (plan, reward, succ), slack in zip(actions[s], slacks[s]):
            rows.append({'plan': plan, 'reward': str(reward), 'next': [[j, str(prob)] for j, prob in sorted(succ.items())], 'slack': str(slack)})
        sparse = [[i, d, l, qty] for (i, d, l), qty in zip(coords, inv) if qty]
        result.append({'day': q, 'inventory': sparse, 'value': str(values[s]), 'chosen': actions[s][policy[s]][0], 'actions': rows})
    return {'status': 'exact_conditional_family', 'interpretation': data['mode'], 'initial': [[s, str(prob)] for s, prob in initial], 'initial_mean': str(sum(prob * values[s] for s, prob in initial)), 'states': result}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    code = 0
    try:
        with open(args.instance, 'rb') as source:
            raw = source.read(1048577)
        require(len(raw) <= 1048576, 'input exceeds byte budget')
        data = json.loads(raw.decode('utf-8'), object_pairs_hook=unique_keys)
        result = solve(data)
    except (ValueError, OSError, RecursionError) as exc:
        result = {'status': 'rejected', 'reason': str(exc)}
        code = 2
    with open(args.output, 'w', encoding='utf-8') as target:
        json.dump(result, target, allow_nan=False, indent=2)
        target.write('\n')
    return code


if __name__ == '__main__':
    raise SystemExit(main())
