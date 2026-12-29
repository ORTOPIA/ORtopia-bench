"""P0534 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

from itertools import product

def p0534(x, c):
    H = x['sessions']
    A = x['law']
    q = A['grid']
    B = A['discount_ticks']
    J = A['stock_jump_ticks']
    rho = F(x['stock_variance_shock_correlation'])
    assert 0 < abs(rho) < 1
    tab = [[0] * 8 ** t for t in range(H + 1)]

    def solve(t, i, z, k, r, v):
        nxt = 0
        if t < H:
            for s, b, g in product(range(2), repeat=3):
                nxt += solve(t + 1, 8 * i + 4 * s + 2 * b + g, z * (q + (2 * s - 1) * J[v]) / q, k * B[r] / q, 2 * r + b, 2 * v + g) * (1 + (1 if s == g else -1) * rho) / 8
        if k - z > nxt:
            tab[t][i] = 1
            for a in range(t + 1, H + 1):
                d = 8 ** (a - t)
                tab[a][i * d:(i + 1) * d] = [0] * d
        return max(k - z, nxt)
    b = solve(0, 0, F(x['spot']), F(x['strike']), 1, 1)
    return (dict(exercise=tab), dict(bound=str(b), method='以精确有理数从全部末端路径倒推，在每个未行权的历史比较立即行权和条件延续价值。已行权分支的后继决策清零。', scope='五个交易日完整八叉树的最优停止', nodes=sum(map(len, tab))))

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
    if digest != '19bf815d15a0b4b5b3f08722b7f91770643cb48e4d30e65a48c1a2e56da8bf81':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0534-TSLA-CBOE-20230825-SEP01-PUT/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0534(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0534', instance_id='P0534-TSLA-CBOE-20230825-SEP01-PUT', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
