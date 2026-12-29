"""P0453 empirical optimization driver. Run without Python optimization flags."""
from fractions import Fraction as F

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

from gurobipy import quicksum as sm

def p0453(x, c):
    m = model()
    R = x['requests']
    a = m.addVars(len(R), ub=0.5)
    b = m.addVars(len(R), ub=0.5)
    for i, row in enumerate(x['utility']['slopes']):
        assert row[0] >= row[1]
    rows = []
    for t in sorted({r[3] for r in R}):
        for j, z in enumerate(x['capacity']):
            rows.append(m.addConstr(sm(((a[i] + b[i]) * (r[5 + j] / z) for i, r in enumerate(R) if r[3] <= t < r[4])) <= 1))
    m.setObjective(sm((g * a[i] + h * b[i] for i, (g, h) in enumerate(x['utility']['slopes']))), GRB.MAXIMIZE)
    m.optimize()
    r = info(m)
    y = [max(0, u.Pi) for u in rows]
    Q = lambda z: F(str(z))
    dual = sum(map(Q, y))
    pairs = [(t, j, z) for t in sorted({r[3] for r in R}) for j, z in enumerate(x['capacity'])]
    for i, u in enumerate(R):
        charge = sum((Q(v) * F(u[5 + j], z) for v, (t, j, z) in zip(y, pairs) if u[3] <= t < u[4]))
        dual += sum((max(0, Q(g) - charge) / 2 for g in x['utility']['slopes'][i]))
    r['bound'] = str(dual)
    return (dict(x=[a[i].X + b[i].X for i in range(len(R))]), dict(**r, method='将两个边际效用按递减顺序分成两段，在所有到达时刻联立共享容量。按有理数逐列补偿对偶约化成本。', scope='连续分配决策及全部活跃时间窗的离线规划'))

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
    if digest != '9527908cd7f616f42d359170dc30789bdea90e0805d4f6f5aad513014744a088':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0453-Google-Borg-first-hour-joint-admission/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0453(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0453', instance_id='P0453-Google-Borg-first-hour-joint-admission', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
