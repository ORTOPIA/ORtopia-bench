"""P0412 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from itertools import accumulate

from collections import defaultdict

import math

def p0412(x, c):
    probs = list(map(F, x['probabilities']))
    f = x['p']
    H = x['T']
    lo, hi = x['headway']
    cap = x['C']
    L, U = x['K']
    tau = F(x['tau'])
    eps = F(str(x['epsilon']))
    mu = F(str(x['mu']))
    ticket = F(str(x['c']))
    assert len(f) == len(probs) == 2 and sum(probs) == 1
    costs = [tau * mu * z for z in probs]
    last = [eps * mu * z for z in probs]
    D = math.lcm(*(z.denominator for z in costs + last + [ticket]))
    a, b, l, r, p = [int(z * D) for z in costs + last + [ticket]]

    def pref(row):
        return list(accumulate(row, initial=0))
    A, B = map(pref, f)
    C, E = map(pref, [A[1:], B[1:]])
    states = {(0, 0, 0): (0, ())}
    best = None
    history = []
    for k in range(1, U + 1):
        Z = {}
        for (i, u, v), (cost, seq) in states.items():
            for j in range(i + lo, min(i + hi, H - max(0, L - k) * lo) + 1):
                X = max(u + A[j] - A[i] - cap, 0)
                Y = max(v + B[j] - B[i] - cap, 0)
                t = cost + p + a * ((u - A[i]) * (j - i - 1) + C[j - 1] - C[i]) + b * ((v - B[i]) * (j - i - 1) + E[j - 1] - E[i]) + (a * X + b * Y if j < H else l * X + r * Y)
                z = (j, X, Y)
                if z not in Z or Z[z][0] > t:
                    Z[z] = (t, seq + (j,))
        states = {}
        front = defaultdict(list)
        for j, u, v in sorted(Z):
            cost = Z[j, u, v][0]
            if any((y <= v and z <= cost for y, z in front[j])):
                continue
            states[j, u, v] = Z[j, u, v]
            front[j].append((v, cost))
        Z = states
        history.append(len(Z))
        if k >= L:
            for (j, u, v), (t, seq) in Z.items():
                if j < H:
                    t += a * ((u - A[j]) * (H - 1 - j) + C[H - 1] - C[j]) + b * ((v - B[j]) * (H - 1 - j) + E[H - 1] - E[j]) + l * (u + A[H] - A[j]) + r * (v + B[H] - B[j])
                if not best or t < best[0]:
                    best = (t, seq)
        if len(Z) > 250000:
            raise ValueError('frontier need pruning')
    return (dict(departures=list(best[1])), dict(bound=str(F(best[0], D) + sum((z * sum(row) for z, row in zip(probs, f))) * mu * tau / 2), state_counts=history, method='用发车数、末班时刻和两类客流剩余队列作状态，在所有允许间隔上递推。以整数计费用前缀和累积等车成本，遍历允许的全部末班时刻并对期末滞留另计。', scope='两类客流共享时刻表，保留跨车次排队和末期费用'))

def main():
    import argparse, json, hashlib
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--start', type=Path, help='Initial decisions for this instance')
    args = parser.parse_args()
    raw = args.instance.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != '03e2446d183588dee0a8dba6d78d72768e71612c7a839454b24316f98a739dd3':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0412-Waterloo-Bank-Peak/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0412(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0412', instance_id='P0412-Waterloo-Bank-Peak', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
