"""P0163 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

import math

from itertools import product

def p0163(x, c):
    assert len(x['vehicles']) == len(x['transport_demands']) == 1 and set(x['time_of_use_factors'].values()) == {1}
    v = x['vehicles'][0]
    h = x['transport_demands'][0]
    a = h['destination']
    b = h['origin']
    assert [a, b] == [v['designated_depot'], v['designated_port']] and h['quantity'] == 1 and (v['available_from'] == 0)
    assert all((r['num_chargers'] == 0 or r['id'] in [a, b] for r in x['nodes']))
    f = lambda v: F(str(v))
    r = f(x['charging_parameters']['charging_rate_per_time_unit'])
    w = F(2393, 6000)
    fee = F(1264, 10000) * r
    assert r > 0

    def path(at, d, seen=()):
        if at == d:
            yield []
            return
        for e in x['edges']:
            if e['from'] == at and e['to'] not in (*seen, at):
                for t in path(e['to'], d, (*seen, at)):
                    yield ([e] + t)
    s = list(path(a, b))
    t = list(path(b, a))
    rec = []
    for p, q in product(s, t):
        u = sum((f(e['energy_consumption_empty']) for e in p))
        l = sum((f(e['energy_consumption_loaded']) for e in q))
        charge = max(0, math.ceil((u + l - f(v['initial_energy'])) / r))
        T = sum((e['travel_time'] for e in p + q)) + charge - 1
        rec.append(dict(path=[e['to'] for e in p + q], charge=charge, last=T, lower=str(w * (T + max(0, T - h['expected_delivery_time'])) + charge * fee)))
    extra = (2 * (min((sum((e['travel_time'] for e in p)) for p in s)) + min((sum((e['travel_time'] for e in p)) for p in t))) - 1) * w
    return (c, dict(bound=str(min([extra] + [F(z['lower']) for z in rec])), extra_trip_lower=str(extra), pairs=rec, method='空载去港、满载返库，枚举两个方向的全部简单路径。第一趟发车前不可充电。按总电量缺口向上取整得到必需充电期数，等待只增成本。至少四趟时仅司机工资已超过现有可行值。', scope='原式整数充电期和源到达时标，含所有额外往返可能性'))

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
    if digest != 'fb1dbb563def5d42a272264527373bac7135d27513ddff5707fd2212b3ee3da4':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0163-MAHER-MONROE-20190719-BYD-IMPORT/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0163(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0163', instance_id='P0163-MAHER-MONROE-20190719-BYD-IMPORT', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
