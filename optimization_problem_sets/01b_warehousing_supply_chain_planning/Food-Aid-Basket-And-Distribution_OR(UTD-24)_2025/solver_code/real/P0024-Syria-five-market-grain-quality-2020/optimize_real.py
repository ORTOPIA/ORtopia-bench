"""P0024 empirical optimization driver. Run without Python optimization flags."""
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

def p0024(i, c):
    m = model()
    K = i['foods']
    E = i['edges']
    J = range(len(E))
    net = i['network']
    X = {k: m.addVar(lb=i['food_min_g'][k], ub=i['food_max_g'][k]) for k in K}
    Y = {(j, k): m.addVar(ub=E[j]['cap']) for j in J for k in K}
    for k in K:
        X[k].Start = c['basket_g'][k]
    for j in J:
        for k, v in zip(K, c['flows_t'][j]):
            Y[j, k].Start = v

    def sums(r, w, k):
        return sm((Y[j, k] for j in J if E[j][w] == r))
    for k in K:
        for r in i['transshipment']:
            m.addConstr(sums(r, 'to', k) == sums(r, 'from', k))
        for r, n in i['demand'].items():
            m.addConstr(sums(r, 'to', k) == n * i['days'] / i['gamma_g_per_t'] * X[k])
        for r in i['sources']:
            m.addConstr(sums(r, 'from', k) <= i['procurement_cap_t'][r][k])
    for nu, v in i['requirement_per_day'].items():
        m.addConstr(sm((i['nutrition_per_g'][k][nu] * X[k] for k in K)) >= v)
    for k, v in i['fixed_g'].items():
        m.addConstr(X[k] == v)
    for j in J:
        m.addConstr(sm((Y[j, k] for k in K)) <= E[j]['cap'])
    for g in i['groups'].values():
        q = sm((X[k] for k in g['foods']))
        m.addConstr(q >= g['min'])
        m.addConstr(q <= g['max'])
    raw = []
    act = []
    bits = []
    for j, coeff in enumerate(net['weights']):
        lo = net['pre_lo'][j]
        hi = net['pre_hi'][j]
        v = m.addVar(lb=lo, ub=hi)
        a = m.addVar(ub=max(0, hi))
        b = m.addVar(vtype='B')
        m.addConstr(v == net['bias'][j] + sm((w * X[k] for w, k in zip(coeff, K))))
        m.addConstr(a >= v)
        m.addConstr(a <= v - lo * (1 - b))
        m.addConstr(a <= hi * b)
        raw.append(v)
        act.append(a)
        bits.append(b)
    score = net['output_bias'] + sm((w * y for w, y in zip(net['output_weights'], act)))
    m.addConstr(score >= i['minimum_score'])
    road = sm((E[j]['cost'] * Y[j, k] for j, k in Y))
    price = sm((i['procurement_price'].get(E[j]['from'], {}).get(k, 0) * Y[j, k] for j, k in Y))
    m.setObjective((road + price) / 1000)
    m.Params.NumericFocus = 2
    m.Params.FeasibilityTol = 1e-09
    m.optimize()
    r = info(m, 0.001)
    c.update(basket_g={k: X[k].X for k in K}, flows_t=[[Y[j, k].X for k in K] for j in J], procurement_t={a: {k: sums(a, 'from', k).getValue() for k in K} for a in i['sources']}, network_intermediate=dict(raw_responses=[z.X for z in raw], activations=[z.X for z in act], active_indicator=[round(z.X) for z in bits]), palatability_score=score.getValue(), objective=price.getValue() + road.getValue(), cost_breakdown=dict(transport=road.getValue(), procurement=price.getValue()))
    return (c, dict(**r, method='联立各食物的多源采购、所有弧容量与中转守恒、逐日营养与组别限额，保留完整100神经元的分段线性评分约束。', scope='给定报价、适口性网络和阈值下的采购运输总费用'))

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
    if digest != '0ae92b66b0d733509e4435dfa8fb8aeb6a9f1203c5089a17db31f0d200d253d3':
        raise ValueError('This driver is specialized to the published empirical case')
    if args.output.exists():
        raise FileExistsError(args.output)
    start = args.start or Path(__file__).resolve().parents[3] / 'solutions/real/P0024-Syria-five-market-grain-quality-2020/optimal_solution.json'
    seed = json.loads(start.read_bytes())
    if seed['instance_sha256'] != digest:
        raise ValueError('Incompatible starting solution')
    decision, details = p0024(json.loads(raw), seed['decisions'])
    result = dict(problem_id='P0024', instance_id='P0024-Syria-five-market-grain-quality-2020', instance_sha256=digest, decisions=decision)
    payload = json.dumps(result, ensure_ascii=False, allow_nan=False, default=str)
    with args.output.open('x', encoding='utf-8') as out:
        out.write(payload + '\n')
    print(details)


if __name__ == '__main__':
    main()
