"""P0524 empirical optimization driver. Run without Python optimization flags."""
from collections import Counter

from fractions import Fraction as F

def p0524(x, c):
    import numpy as np
    from scipy.special import gammainc
    from scipy.stats import poisson
    from functools import lru_cache
    import heapq
    mu, g, T, h, w = map(lambda v: float(F(v)), (x['mu_per_min'], x['gamma_per_min'], x['minutes'], x['staff_cost'], x['loss_per_abandon']))
    assert mu > g > 0 and h > 0 and (w > 0)
    d = Counter(x['arrival_counts_by_day'].values())
    a = np.array(list(d))
    mass = np.array(list(d.values())) / sum(d.values())
    N = 155
    z = np.arange(N + 1)
    B = 6
    rate = (a.max() / T + g * N + (mu - g) * B) * 1.001
    r = rate * T
    K = int(poisson.isf(1e-17 if False else 1e-15, r)) + 100
    tail = poisson.sf(N - 1, a.max()) * a.max() * w + poisson.sf(K - 1, r) * r * w
    assert tail < 1e-10
    coef = gammainc(np.arange(1, K + 1), r)
    up = a[:, None] / (rate * T)

    @lru_cache(None)
    def loss(s):
        down = (mu * np.minimum(z, s) + g * np.maximum(z - s, 0)) / rate
        stay = 1 - up - down
        stay[:, -1] += up[:, 0]
        p = np.zeros_like(stay)
        p[:, 0] = mass
        reward = w * g / rate * np.maximum(z - s, 0)
        y = 0.0
        for k in range(K):
            y += coef[k] * np.sum(p.sum(axis=0) * reward)
            q = p * stay
            q[:, 1:] += p[:, :-1] * up
            q[:, :-1] += p[:, 1:] * down[1:]
            p = q
        return y
    obj, staff = min(((s * h + loss(s), s) for s in range(B + 1)))
    assert obj < B * h
    intervals = [(h * i + loss(i + 1), i, i + 1) for i in range(B)]
    heapq.heapify(intervals)
    while obj - intervals[0][0] > 6e-08 and loss.cache_info().currsize < 2800:
        _, l, u = heapq.heappop(intervals)
        a1 = (l + u) / 2
        v = loss(a1)
        if a1 * h + v < obj:
            obj, staff = (a1 * h + v, a1)
        for a0, b0 in [(l, a1), (a1, u)]:
            heapq.heappush(intervals, (h * a0 + loss(b0), a0, b0))
    lower = intervals[0][0] - 1e-09
    return (dict(staff=staff, policy='Serve min(population, staffing) at all times.'), dict(bound=lower, upper=obj + 1e-09, tail_bound=tail, nodes=N, terms=K, evaluations=loss.cache_info().currsize, method='服务率高于放弃率，耦合下满负荷服务同时最小化人数和排队。人员增多时放弃损失单调不增，用区间左端人员成本加右端放弃损失作全区间下界。人员成本排除6及以上，大于155次到达与泊松截断用尾部一阶矩控制。', scope='非负实数人员域，22天泊松混合总体，数值全局误差界'))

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
    if digest != 'c74b2cf4638267505251495b86040db866675301eb77ba2d141ff104eabd83a5':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/IV-04/bounds.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0524(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0524', instance_id='IV-04', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
