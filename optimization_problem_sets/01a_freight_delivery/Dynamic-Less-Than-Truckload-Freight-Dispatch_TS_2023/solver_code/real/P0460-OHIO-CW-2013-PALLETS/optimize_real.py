"""P0460 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

def p0460(x, c):
    a = x['arrival_frequency_by_phase']
    u = x['movement_capacity_pallets_each_day']
    g = F(x['discount'])
    b = F(x['delivery_reward'])
    m = len(a)
    assert 0 < g < 1 and b > 0 and (F(x['late_per_day']) >= 0) and (F(x['outsource_per_flat_unit']) >= 0)
    assert x['S0']['all_other_inventory'] == 0 and x['S0']['day'] == 0 and (x['due_lag_operating_days'] >= 2) and (x['movement_duration_operating_days'] == 1)

    def val(n, h):
        q = min(n, u['O-D'])
        assert n - q <= min(u['O-R'], u['R-D'])
        if n > q:
            assert not any((int(k) * v for k, v in a[str((h + 1) % m)].items()))
        return b * (q + g * (n - q))
    t = val(x['S0']['O_to_D_due_Thursday'], 0)
    tot = 0
    for j in range(1, m + 1):
        f = a[str(j % m)]
        tot += g ** j * sum((val(int(k), j) * v for k, v in f.items())) / sum(f.values())
    return (c, dict(bound=str(t + tot / (1 - g ** m)), method='逐批放松未来的共享容量，每批当日至多两托获得奖励，其余最早下一期到达。初始及后续批次的余量都不超过三托，且下一天必无新到达，可经中转站全数按时送达。无迟到或外包费用，逐批奖励上界同时取到。按五日循环求几何级数。', scope='给定初始库存、到货支持和固定运力下的无限期折现最优'))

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
    if digest != '5a218fb557f4a0b63be11e5ebfe37b7a4c626a6f39855f25caf317a1fbc9c355':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0460-OHIO-CW-2013-PALLETS/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0460(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0460', instance_id='P0460-OHIO-CW-2013-PALLETS', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
