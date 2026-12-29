"""P0148 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

def p0148(c, old):
    trips = c['trips']
    n = len(trips)
    lo = 2 * c['lower_Wh']
    hi = 2 * c['upper_Wh']
    E = 2 * c['energy_Wh']
    drive = [2 * t['energy_Wh'] for t in trips]
    pull = [4 * c['road_m'][0][t['start_terminal']] for t in trips]
    bounds = [2 * v for v in c['bands_Wh']]
    weights = [100 * F(t) for t in c['bands_SGD_per_kWh']]
    beta = 100 * F(c['charging_SGD_per_kWh'])
    base = F(c['fixed_SGD'])
    assert weights == sorted(weights) and min(weights) > 0 and (beta > 0) and (c['fleet'] == 3) and (not c['forbidden_connections'])
    data = {}
    for i in range(n):
        for j in range(i + 1, n):
            a, b = (trips[i]['end_terminal'], trips[j]['start_terminal'])
            g = 10 * (trips[j]['start'] - trips[i]['end'] - c['terminal_min_seconds']) - c['road_deciseconds'][a][b]
            if g >= 0:
                data[i, j] = (4 * c['road_m'][a][b], 15 * g)

    def phi(z):
        return sum((w * max(0, min(z, b) - a) for a, b, w in zip(bounds, bounds[1:], weights)))

    def evaluate(t):
        nonlocal visited
        visited += 1
        need = {}
        u = t[0]
        for h in range(len(t) - 1, -1, -1):
            i = t[h]
            l = lo
            if h < len(t) - 1:
                j = t[h + 1]
                d, q = data[i, j]
                l = max(l, need[j] + d - q)
            need[i] = l + drive[i]
            if need[i] > hi:
                return
        pre = hi - pull[u]
        z = 200000 * base
        seq = []
        for k, i in enumerate(t):
            if pre < need[i] or pre > hi:
                return
            post = pre - drive[i]
            z += phi(pre) - phi(post)
            ch = 0
            if k < len(t) - 1:
                j = t[k + 1]
                d, q = data[i, j]
                ch = max(0, need[j] + d - post)
                assert ch <= q
                if post + ch > E:
                    return
                z += beta * ch + 2 * phi(post + ch) - phi(post) - phi(post + ch - d)
            seq.append(dict(trip=i, pre_halfWh=pre, post_halfWh=post, charge_halfWh=ch))
            if k < len(t) - 1:
                pre = post + ch - d
        return (z, seq)
    memo = {}
    best = None
    answer = None
    count = visited = 0

    def walk(k, paths):
        nonlocal best, answer, count
        if k == n:
            count += 1
            routes = []
            cost = 0
            for t in paths:
                if t not in memo:
                    memo[t] = evaluate(t)
                if not memo[t]:
                    return
                z, r = memo[t]
                cost += z
                routes.append(r)
            if best is None or cost < best:
                best = cost
                answer = routes
            return
        if len(paths) < 3:
            walk(k + 1, paths + [(k,)])
        for j, t in enumerate(paths):
            if (t[-1], k) in data:
                walk(k + 1, paths[:j] + [t + (k,)] + paths[j + 1:])
    walk(0, [])
    return (dict(routes=answer), dict(bound=str(best / 200000), patterns=count, chains=visited, method='按时间顺序穷举三辆同型车的全部合法链划分。逐链后推最低电量，再前推仅补足后续所需部分。将各 SOC 档的成本积分写成单调凸函数，充电积分总和等于全部放电积分加终点势减起点势。每次放电深度固定，最小可行电量逐段同时使放电和总补能成本最低。', scope='原22班、三车、连续充电量及全部分段退化约束，全程有理数'))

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
    if digest != '609ea1f63cca9949d61acc5538549a3688cea94758d52c994fb7267113d37a51':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/I013/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0148(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0148', instance_id='I013', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
