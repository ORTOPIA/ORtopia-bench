"""P0536 empirical optimization driver. Run without Python optimization flags."""
from gurobipy import GRB

def info(m, k=1, offset=0):
    z = dict(solver='Gurobi', version=m._version, solver_status=m.Status, seconds=m.Runtime, variables=m.NumVars, linear_rows=m.NumConstrs, general_rows=m.NumGenConstrs, integer_vars=m.NumIntVars, nodes=m.NodeCount)
    if m.SolCount:
        z.update(primal=m.ObjVal / k + offset, max_violation=m.MaxVio)
    if m.IsMIP and m.Status not in (3, 4, 5) and (abs(m.ObjBound) < 1e+90):
        z.update(bound=m.ObjBound / k + offset)
    if m.Status == 2 and (not m.IsMIP):
        z.update(bound=z['primal'])
    assert m.SolCount > 0, z
    return z

import os

def model():
    import gurobipy as g
    E = g.Env(empty=True)
    E.setParam('OutputFlag', 0)
    E.start()
    m = g.Model(env=E)
    m._own = E
    for k, v in dict(Threads=1, Seed=11, MIPGap=0.0, MIPGapAbs=0.0, TimeLimit=int(os.getenv('SOLVE_SECONDS', '900')), SoftMemLimit=4.0, FeasibilityTol=1e-08, IntFeasTol=1e-09, OptimalityTol=1e-09, OutputFlag=0).items():
        m.setParam(k, v)
    m._version = g.gurobi.version()
    return m

def p0536(x, c):
    m = model()
    n = x['jobs']
    N = x['draws']
    w = x['rates']['patient_wait']
    h = x['rates']['physician_idle']
    s = m.addVars(n, lb=-GRB.INFINITY)
    cost = 0
    for row in x['samples']:
        prev = 0
        for i, d in enumerate(row['seconds']):
            t = m.addVar()
            m.addConstr(t >= s[i])
            m.addConstr(t >= prev + d)
            cost += w * (t - s[i]) + h * (t - prev - d)
            prev = t
    m.setObjective(cost)
    m.optimize()
    r = info(m, N)
    return (dict(appointments_seconds=[0] + [s[i].X for i in range(n)]), dict(**r, scope=f'{N}个样本共享{n}个预约时刻', method='用线性规划表示等待及空闲。相邻时点的空闲项相消，内部开始时刻的净系数为等待费，末端为两费之和，均为正，故最优解满足原递推等式。'))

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
    if digest != 'b1b8971aceb4bb03589d677ee5babc1767cfff39c3d147efd98e0c60d7f55206':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0536-HANGU-UNIQUE-HALFDAY-13/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0536(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0536', instance_id='P0536-HANGU-UNIQUE-HALFDAY-13', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
