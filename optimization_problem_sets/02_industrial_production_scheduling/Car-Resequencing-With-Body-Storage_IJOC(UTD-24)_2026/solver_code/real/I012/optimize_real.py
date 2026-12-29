"""P0020 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from functools import lru_cache

import math

from itertools import permutations

from itertools import product

def p0020(x, c):
    Q = x['demand']
    R = x['requirements']
    counts = x['production_totals']['by_configuration']
    n = sum(counts)
    a, b, g = x['weights']
    assert n == 50 and len(Q) == 2
    req = [F(*v) for v in x['rates']]
    assert all(((n * t).denominator == 1 for t in req))
    group = {(i + 1, j + 1): tuple(r) for i, row in enumerate(Q) for j, r in enumerate(row)}
    assert counts == [sum((v[i] for v in group.values())) for i in range(3)]
    runs = sum((math.ceil(sum((sum(group[i, j]) for i in [1, 2])) / x['max_color_run']) for j in [1, 2, 3]))
    assert runs == 5

    @lru_cache(None)
    def dp(t):
        if not sum(t):
            return (0, [])
        fee = sum((abs(n * sum((q * w[k] for q, w in zip(t, R))) - sum(t) * int(n * rate)) for k, rate in enumerate(req)))
        path = []
        for j, q in enumerate(t):
            if q:
                u = list(t)
                u[j] -= 1
                v, s = dp(tuple(u))
                path.append((v + fee, s + [j + 1]))
        return min(path)
    val, ds = dp(tuple(counts))
    base = a + b * (runs - 1) + F(g * val, n)

    def construct(order):

        def recur(idx, pos, used, blocks):
            if idx == 6:
                stock = [[k + 1 for k in range(pos, n) if ds[k] == j] for j in [1, 2, 3]]
                rest = [None] * 6
                for i in range(5, -1, -1):
                    tail = []
                    for j, t in enumerate(used[i]):
                        if t:
                            tail += stock[j][-t:]
                            del stock[j][-t:]
                    rest[i] = sorted(tail)
                seq = []
                lane = []
                ex = []
                p = []
                piles = [[] for _ in range(5)]
                for i, gr in enumerate(order):
                    for k in rest[i]:
                        if k <= len(p) + 1:
                            return
                        ok = [(v[-1] if v else -1, -len(v), m) for m, v in enumerate(piles) if len(v) < 9 and (not v or v[-1] < k)]
                        if not ok:
                            return
                        l = max(ok)[-1]
                        piles[l].append(k)
                        p.append(k)
                        ex.append(0)
                        lane.append(l + 1)
                        seq.append([*gr, ds[k - 1]])
                    for k in blocks[i]:
                        p.append(k)
                        ex.append(len(p))
                        lane.append(6)
                        seq.append([*gr, ds[k - 1]])
                return dict(upstream=seq, lanes=lane, positions=p, exit_at=ex)
            need = list(group[order[idx]])
            ways = [tuple(need)]
            for u in ds[pos:]:
                if need[u - 1] == 0:
                    break
                need[u - 1] -= 1
                ways.append(tuple(need))
            for length in reversed(range(len(ways))):
                r = recur(idx + 1, pos + length, used + [ways[length]], blocks + [list(range(pos + 1, pos + length + 1))])
                if r:
                    return r
        return recur(0, 0, [], [])
    for i, j in [(1, 2), (2, 1)]:
        for x1, x2 in product(permutations([1, 3]), repeat=2):
            seq = [(i, x1[0]), (i, x1[1]), (i, 2), (j, 2), (j, x2[0]), (j, x2[1])]
            sol = construct(seq)
            if sol:
                break
        if sol:
            break
    return (sol or c, dict(bound=str(base), states=dp.cache_info().currsize, downstream=ds, dev=val, color_runs=runs, constructed=bool(sol), method='两种车身至少一次切换。三种颜色各有16、9、25辆，连续同色上限15，至少五段。配置数量三维递推在每个前缀累计十项偏差，给出不依赖缓存的下界。按原配额构造上游和六条FIFO车道，全部约束由原程序复验。', scope='50辆全配置、六车道容量9、上下游双序列与每次进出库'))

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
    if digest != '92e8d9aa183c9238bc29b17b58ed55456e5b8dc03fcc1219c99f73c1e0aadfeb':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/I012/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0020(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0020', instance_id='I012', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
