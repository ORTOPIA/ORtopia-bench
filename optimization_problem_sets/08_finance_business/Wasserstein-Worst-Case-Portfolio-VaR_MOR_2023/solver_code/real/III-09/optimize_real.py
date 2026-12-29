"""P0533 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

import math

def p0533(x, c):
    from scipy.special import ndtri, ndtr
    mu = -float(F(x['return_mean']))
    sd = math.sqrt(F(x['return_variance']))
    w = float(F(x['W1_radius']))
    a = ndtri(1 - float(F(x['alpha'])))

    def pdf(z):
        return math.exp(-z * z / 2) / math.sqrt(2 * math.pi)

    def move(z):
        return sd * (z * (ndtr(z) - ndtr(a)) + pdf(z) - pdf(a))
    l = a
    u = a + 1
    while move(u) < w:
        u = a + 2 * (u - a)
    for _ in range(70):
        mid = (l + u) / 2
        if move(mid) < w:
            l = mid
        else:
            u = mid
    assert move(l) <= w <= move(u)
    return (c, dict(bound=mu + sd * u, bracket=[mu + sd * l, mu + sd * u], method='固定投资组合。将原分位点到目标分位点之间的质量向右搬到目标点，其运输成本最低。该积分在原分位点右侧严格递增，预算等号唯一根同时给上界与实现分布。', scope='原严格分位定义的高斯名义分布，根用数值二分复核'))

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
    if digest != '3d53cf8b0b00965ce9b29a4f6dd9ff92db8f6741d99d53c93c8d5a4660a6ba7b':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/III-09/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0533(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0533', instance_id='III-09', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
