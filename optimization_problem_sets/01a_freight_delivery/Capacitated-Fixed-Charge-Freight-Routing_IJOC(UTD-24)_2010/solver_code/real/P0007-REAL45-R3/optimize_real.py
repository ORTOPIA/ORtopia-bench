"""P0007 empirical optimization driver. Run without Python optimization flags."""
from collections import defaultdict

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

def p0007(x, c):
    m = model()
    u = x['trucks']
    S = x['classes']
    T = range(len(u))
    a = m.addVars(T, vtype='B')
    flow = defaultdict(list)
    b = {}
    toll = 0
    for i, l in enumerate(S):
        for t, h in zip(l['eligible'], l['earliness_charge_per_piece'], strict=True):
            y = m.addVar(vtype='I', ub=l['count'])
            b[i, t] = y
            flow[t].append(y * l['payload_grams'])
            toll += y * h
            m.addConstr(y <= a[t] * l['count'])
            y.Start = c['assignments'][i].count(t)
        m.addConstr(sm((b[i, t] for t in l['eligible'])) == l['count'])
    used = {t for w in c['assignments'] for t in w}
    for t in T:
        m.addConstr(sm(flow[t]) <= u[t]['payload_limit_grams'] * a[t])
        a[t].Start = int(t in used)
    m.setObjective(toll + sm((a[t] * u[t]['fixed_cost'] for t in T)))
    m.optimize()
    k = info(m)
    return (dict(assignments=[[t for t in l['eligible'] for _ in range(round(b[i, t].X))] for i, l in enumerate(S)]), dict(**k, method='同一批次同重同价件用整数件数建模，按卡车汇总共享容量，再展开为全部逐件分配。各车道载重不超过非负总载重。', scope='15,707 件，不可拆分货运全模型'))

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
    if digest != '94e872f0c139588ce0fa626e495b0ccd3e6b9a478dd5c871c8fcafea563d894a':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0007-REAL45-R3/bounds.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0007(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0007', instance_id='P0007-REAL45-R3', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
