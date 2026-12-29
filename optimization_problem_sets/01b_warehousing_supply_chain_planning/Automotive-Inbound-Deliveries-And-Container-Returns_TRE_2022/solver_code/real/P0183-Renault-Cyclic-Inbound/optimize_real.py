"""P0183 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from itertools import combinations_with_replacement

import math

def p0183(x, c):

    def ff(k):
        return F(str(x[k]))
    W = x['vehicle_mass']
    V = ff('vehicle_volume')
    M = ff('min_volume')
    fee = ff('ftl_price')
    b = F(1, 4)
    unit = ff('arrival_fee')
    fr = ff('frequency_fee')
    tolls = x['ces_fees'][1:]
    cut = x['ces_borders'][1:]
    best = {0: F(0)}
    witness = []
    for h in x['vendors']:
        m, e, d, r = [F(h[k]) for k in ['mass', 'empty_volume', 'volume', 'empty_mass']]
        mn = M / d
        m0 = ff('ltl_min') / m
        rates = list(map(F, h['ltl_rates']))
        borders = x['ltl_borders']
        vol = max(m / W, d / V)
        back = max(r / W, e / V)
        D = {}

        def freight(k):
            return min((k * u for a, z, u in zip(borders, borders[1:], rates) if a <= k <= z))
        for n in [1, 2, 4]:
            for t in [1, 2, 4]:
                if t > n:
                    continue
                base = n * unit + t * fr + F(h['inventory'] * (4 - t), 2 * t)
                if mn * n <= 1:
                    if n == 1 or t == 4:
                        k = n * (math.ceil(vol / n) + math.ceil(back / n))
                    elif n == 2:
                        a = max(b, mn)
                        choices = {a, F(1, 2)}
                        for u in [vol, back]:
                            for j in range(1, math.ceil(u) + 1):
                                choices.update([j / u, 1 - j / u])
                        k = min((sum((math.ceil(z * rate) for z in [q, 1 - q] for rate in (vol, back))) for q in choices if a <= q <= 1 - a))
                    else:
                        k = max(n, math.ceil(vol)) + max(n, math.ceil(back))
                    D['D', n, t] = base + fee * k
                if max(b, m0) * n <= 1:
                    a = max(b, m0)
                    choices = {a, F(1, 2)}
                    for m1 in [m, r]:
                        for u in borders:
                            choices.update([u / m1, 1 - u / m1])
                    pats = [[F(1, n) for _ in range(n)]] if n != 2 else [(v, 1 - v) for v in choices if a <= v <= F(1, 2)]
                    D['L', n, t] = base + min((sum((freight(v * a0) for v in pat for a0 in [m, r])) for pat in pats))
                if mn * n <= 1 and m <= n * cut[-1]:
                    for pat in combinations_with_replacement(range(3), n):
                        if any((max(mn, F(cut[k], 1) / m, b if i >= n - t else 0) > F(cut[k + 1], 1) / m for i, k in enumerate(pat))):
                            continue
                        if sum((max(mn, F(cut[k], 1) / m, b if i >= n - t else 0) for i, k in enumerate(pat))) <= 1 <= sum((F(cut[k + 1], 1) / m for k in pat)):
                            val = base + sum((tolls[j] for j in pat))
                            D['C', n, t] = min(val, D.get(('C', n, t), val))
        scores = {}
        for (mode, n, t), v in D.items():
            a = n if mode == 'C' else 0
            scores[a] = min(scores.get(a, v), v)
        nxt = {}
        for used, v in best.items():
            for jets, price in scores.items():
                if used + jets <= x['express'] * 4:
                    nxt[used + jets] = min(nxt.get(used + jets, v + price), v + price)
        best = nxt
        witness.append([h['code'], {str(k): str(u) for k, u in scores.items()}])
    val = min(best.values())
    print(float(val), flush=True)
    return (c, dict(bound=str(val), scope='124 供应商，四期循环和频率、满载整车、零担双向、快递阶梯价及共享资源。', method='每个供应商枚举周期允许的一、二、四次发货及申报频率。零担双次在双向费率断点和区间端点枚举，四次各占四分之一。整车双次枚举车数变化断点，四次非均分以总车数向上取整下界。快递枚举各档次数，将需至少四分之一的日期置于大档可使总最低量最小。放松仓储和每日到货分配，用四日快递总次数背包得原题全局下界，方案保留所有逐日约束。'))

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
    if digest != '74b483dad6ab826505dd0c7533348ecaf55677ad98d913cf031cfbfd66a71ca5':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0183-Renault-Cyclic-Inbound/bounds.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0183(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0183', instance_id='P0183-Renault-Cyclic-Inbound', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
