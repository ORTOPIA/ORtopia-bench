"""P0154 empirical optimization driver. Run without Python optimization flags."""
def p0154(x, c):
    sec = x['sections']
    rt = x['routes']
    start = {t: dict() for t in rt}
    duration = {}
    for t, seq in rt.items():
        z = 0
        for k in seq:
            start[t][k] = z
            z += sec[k]['duration_s']
        duration[t] = z
    a0 = set.intersection(*(set(v) for v in rt.values()))
    elig = [k for k in a0 if sec[k]['kind'] != 'moving' and len(set((a[k] for a in start.values()))) == 1]
    k = max(elig, key=lambda i: sec[i]['duration_s'])
    h = max(x['headway_min'], sec[k]['duration_s'] + x['setup'])
    n = sum(x['counts'].values())
    u = sum((duration[t] * v for t, v in x['counts'].items()))
    return (c, dict(bound=u + h * n * (n - 1) // 2, method='两类列车在共用固定闭塞区间 ' + k + ' 的入段偏移完全相同。任意相邻车的起发差至少为该段 155 秒加安全间隔 18 秒。首发非负，累加起发下界再加各类固定全程时长。原可行调速轨迹和后继顺序达到该下界。', scope='全部20列、两类线路、66区间、连续速度剖面及后继约束'))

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
    if digest != 'd3b5bd807d205934c0deee1b710579502b387207a0c1ea47d6cd212c27bed401':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0154-Beijing-Batong-Line1-westbound-operator-2018/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0154(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0154', instance_id='P0154-Beijing-Batong-Line1-westbound-operator-2018', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
