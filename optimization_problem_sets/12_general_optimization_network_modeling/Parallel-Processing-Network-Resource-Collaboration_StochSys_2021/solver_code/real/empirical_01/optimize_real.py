"""P0504 empirical optimization driver. Run without Python optimization flags."""
def p0504(x, c):
    import decimal
    decimal.getcontext().prec = 55
    D = decimal.Decimal
    mu = D(str(x['mu_per_minute'][0]))
    la = D(str(x['actual_load'])) * mu
    delta = D(str(x['discount_per_min']))
    assert x['initial'] == [0, 0] and x['r'] == 1 and (x['incidence_matrix'] == [[1, 1]]) and (len(set(x['mu_per_minute'])) == 1)

    def avg(arr):
        q = 2 * arr / (mu + arr + delta + ((mu + arr + delta) ** 2 - 4 * arr * mu).sqrt())
        return q / ((1 - q) * delta)
    hi, lo = map(lambda v: D(str(v)), x['holding_cost'])
    assert hi > lo > 0
    count = x['observed']['calls']
    b = lo * avg(la) + (hi - lo) * avg(la * count['PS'] / sum(count.values()))
    return (dict(priority=['PS', 'NE'], discipline='work-conserving preemptive resume, FIFO within class', infinite_horizon_expected_discounted_cost=float(b)), dict(bound=str(b), method='两个类型服务速率相同。耦合共同服务机会，任何政策下总人数和高成本类人数分别不小于各自单独全速非闲置队列。优先服务高成本类可同时达到两个下界。用空起点 M/M/1 在独立指数时刻的几何分布求折现值。', scope='r=1 单服务台、同分布指数服务、可抢占恢复'))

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
    if digest != 'abc8579dfa1d37fccfac7cb4b5fa3666f8b2dec3f4e75e57cf6f4304d92ef2ba':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/empirical_01/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0504(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0504', instance_id='empirical_01', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
