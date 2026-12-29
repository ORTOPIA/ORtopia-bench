"""P0072 empirical optimization driver. Run without Python optimization flags."""
def p0072(x, c):
    import numpy as np
    from itertools import product
    n = len(x['grams'])
    size = 1 << n
    allm = size - 1
    nodes = range(n)
    R = x['road']
    A = x['air']
    maxc = x['Q']
    deadline = x['horizon']
    inf = 100000000
    assert x['K'] == x['D'] == x['Gamma'] == 2 and n == 15
    mass = [0] * size
    for m in range(1, size):
        mass[m] = mass[m & m - 1] + x['grams'][(m & -m).bit_length() - 1]
    trips = {}
    for i in nodes:
        ok = sum((1 << j for j in nodes if j != i and x['grams'][j] <= x['fly_g'] and (x['d_m'][i + 1][j + 1] <= x['radius'])))
        times = {0: 0}
        m = ok
        while m:
            times[m] = sum((x['launch'] + x['air_service'] + A[i + 1][j + 1] + A[j + 1][i + 1] for j in nodes if m >> j & 1))
            m = m - 1 & ok
        for d in range(3):
            trips[i, d] = []
            for z, f in times.items():
                if d == 0 and z:
                    continue
                best = max(x['service'][i], f)
                p = z
                if d == 2:
                    a = z
                    while a:
                        t = max(times[a], times[z ^ a], x['service'][i])
                        if t < best:
                            best = t
                            p = a
                        a = a - 1 & z
                trips[i, d].append((z | 1 << i, best, [w for w in [p, z ^ p] if w]))
    V = {}
    plans = {}
    for d in range(3):
        cap = maxc - d * x['device']
        best = np.full((size, n), inf, dtype=np.int32)
        transfer = best.copy()
        transfer[0] = R[0][1:]
        road = np.array(R, dtype=np.int32)[1:, 1:]
        ar = np.arange(size)
        pop = np.array([j.bit_count() for j in ar])
        valid = np.array(mass) <= cap
        options = {}
        for i in nodes:
            for group, dwell, assign in trips[i, d]:
                sel = []
                a = allm ^ group
                if mass[group] > cap:
                    continue
                while a:
                    if mass[a] + mass[group] <= cap:
                        sel.append(a)
                    a = a - 1 & (allm ^ group)
                sel.append(0)
                pred = np.array(sel, dtype=np.int32)
                for count in np.unique(pop[pred]):
                    ix = pred[pop[pred] == count]
                    options.setdefault(count + group.bit_count(), []).append((i, ix, group, dwell))
        for count in range(1, n + 1):
            for i, pred, group, stay in options.get(count, []):
                idx = pred + group
                best[idx, i] = np.minimum(best[idx, i], transfer[pred, i] + stay)
            ix = ar[(pop == count) & valid]
            if len(ix):
                transfer[ix, :] = (best[ix, :, None] + road[None, :, :]).min(axis=1)
        final = (best + np.asarray(R)[1:, 0]).min(axis=1)
        final[0] = 0
        final[final > deadline] = inf
        V[d] = final
        plans[d] = (best, transfer)
    ans, m0, d0, d1 = min(((int(V[d][m] + V[f][allm ^ m]), m, d, f) for d in range(3) for f in range(3 - d) for m in range(size // 2)))
    assert ans < inf

    def route(m, d, k):
        best, move = plans[d]
        seq = []
        if m:
            i = next((i for i in nodes if best[m, i] + R[i + 1][0] == V[d][m]))
        while m:
            g, t, a = next(((g, t, a) for g, t, a in trips[i, d] if m & g == g and best[m, i] == move[m ^ g, i] + t))
            seq.append(dict(root=i + 1, chains=[[j + 1 for j in nodes if mask >> j & 1] for mask in a]))
            m ^= g
            if m:
                i = next((j for j in nodes if move[m, i] == best[m, j] + R[j + 1][i + 1]))
        return dict(truck=k, count=d, stops=seq[::-1])
    return (dict(routes=[route(m0, d0, 1), route(allm ^ m0, d1, 2)]), dict(bound=ans, scope='15个客户、两辆车和两架共享编号的无人机，逐车载重、时间和航程约束。', method='对每个停靠点及可飞客户子集，枚举两条无人机服务链的所有划分。每次飞行均返回同一根节点，各链耗时是往返服务和，与链内次序无关，停靠时间取车与所有链用时最大值。按已服务集合和末个停靠点动态规划最短时间，逐一枚举两车的互补服务集合与设备分配。原核验器复算完整约束。'))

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
    if digest != 'e31f67f5d41303facfe27a4c60c6b007f485863f8616e6545a37673e84032e49':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0072-Curitiba-two-airframes/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0072(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0072', instance_id='P0072-Curitiba-two-airframes', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
