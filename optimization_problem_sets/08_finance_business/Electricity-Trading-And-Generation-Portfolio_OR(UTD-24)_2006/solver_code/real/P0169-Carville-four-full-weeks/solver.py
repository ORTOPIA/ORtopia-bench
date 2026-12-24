import json
import math
import os
import sys
import time
from fractions import Fraction


def main():
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = time.monotonic() + seconds
    import gurobipy as gp
    from gurobipy import GRB

    def number(x):
        return float(Fraction(x))

    with open(sys.argv[1], encoding='utf-8') as stream:
        data = json.load(stream)
    periods = data['periods']
    pg = {tuple(map(int, k.split(','))): number(v) for k, v in data['PG'].items()}
    initial = [list(map(number, p['initial_short'])) for p in periods]
    gas_initial = number(data['all_initial_gas_long_positions'])
    alpha = number(data['alpha'])
    retail, ml = number(data['P']), number(data['ML'])
    gmin, gmax = number(data['q']), number(data['Q'])
    a, b = number(data['a']), number(data['b'])
    up, down = int(data['L']), int(data['l'])
    hours = (16, 8)
    offset = 0
    profits, decisions = [], {}

    def put(name, *args):
        key = name + '[' + ','.join(map(str, args[:-1])) + ']'
        decisions[key] = args[-1]

    for t, week in enumerate(periods, 1):
        blocks = week['blocks']
        n = len(blocks)
        h = [int(block['H']) for block in blocks]
        peak = [hours.index(x) for x in h]
        demand = [number(block['D']) for block in blocks]
        spot_price = [number(block['PS']) for block in blocks]
        old = initial[t - 1]
        cap = [min(number(v), alpha * math.fsum(row[e] for row in initial[t - 1:]))
               for e, v in enumerate(week['additional_strip_sale_cap'])]
        strip = [n * 0.5 * hours[e] * number(week['strip_prices'][e]) for e in range(2)]
        cheapest = min(range(1, t + 1), key=lambda k: pg[k, t])
        quote = pg[cheapest, t]
        days = {}
        for j, block in enumerate(blocks):
            days.setdefault(block['date'], []).append(j)
        avail = [min(int(data['available'][offset + j]), int(data['forced'][offset + j]))
                 for j in range(n)]
        offset += n
        pt = number(week['PT'])

        def balances(sales, gen):
            fuel = [a + b * g for g in gen]
            gas = math.fsum(fuel)
            zg = quote * (gas - gas_initial)
            zp = [-strip[e] * sales[e] for e in range(2)]
            sp = [demand[j] + old[e] + sales[e] - gen[j] for j, e in enumerate(peak)]
            contrib = [h[j] * (demand[j] * retail - sp[j] * spot_price[j]) - zg / n
                       for j in range(n)]
            profit = math.fsum(contrib) - math.fsum(zp)
            slacks = [profit - pt] + [math.fsum(contrib[j] for j in js)
                                      - (2.0 / n) * math.fsum(zp) + ml
                                      for js in days.values()]
            return fuel, gas, zg, zp, sp, contrib, profit, min(slacks)

        with gp.Model() as model:
            model.Params.OutputFlag = 0
            model.Params.Threads = 2
            model.Params.FeasibilityTol = 1e-9
            model.Params.IntFeasTol = 1e-9
            model.Params.OptimalityTol = 1e-9
            model.Params.MIPGap = 0
            model.Params.MIPGapAbs = 1e-7
            sale = [model.addVar(lb=0, ub=v) for v in cap]
            u = [model.addVar(vtype=GRB.BINARY, ub=v) for v in avail]
            g = model.addVars(n, lb=min(0.0, gmin), ub=max(0.0, gmax))
            for j in range(n):
                model.addConstr(g[j] >= gmin * u[j])
                model.addConstr(g[j] <= gmax * u[j])
                prev = int(data['U0'][t - 1]) if j == 0 else u[j - 1]
                for k in range(j + 1, min(n, j + up)):
                    model.addConstr(u[j] - prev <= u[k])
                for k in range(j + 1, min(n, j + down)):
                    model.addConstr(prev - u[j] <= 1 - u[k])

            # All segments share the same period gas expense. In particular,
            # generation in one segment affects the contribution of every day.
            gas_purchases = n * a + b * g.sum() - gas_initial
            model.addConstr(gas_purchases >= 0)
            block_gas_cost = (quote / n) * gas_purchases
            forward_revenue = gp.quicksum(strip[e] * sale[e] for e in range(2))
            c = []
            for j, e in enumerate(peak):
                sp = demand[j] + old[e] + sale[e] - g[j]
                c.append(h[j] * (demand[j] * retail - spot_price[j] * sp) - block_gas_cost)
            obj = gp.quicksum(c) + forward_revenue
            profit_row = model.addConstr(obj >= pt)
            day_rows = [model.addConstr(gp.quicksum(c[j] for j in js)
                                        + (2.0 / n) * forward_revenue >= -ml)
                        for js in days.values()]
            model.setObjective(obj, GRB.MAXIMIZE)
            model.update()
            rows = [profit_row] + day_rows
            rhs = [r.RHS for r in rows]
            candidate = None
            for margin in (2e-6, 0.0, 1e-4):
                for r, value in zip(rows, rhs):
                    r.RHS = value + margin
                model.Params.TimeLimit = max(0.05, (deadline - time.monotonic() - 2.0)
                                             / (len(periods) - t + 1))
                model.optimize()
                if not model.SolCount:
                    continue
                status = [int(round(v.X)) for v in u]
                sales = [min(cap[e], max(0.0, v.X)) for e, v in enumerate(sale)]
                gen = [min(gmax, max(gmin, g[j].X)) if status[j] else 0.0 for j in range(n)]
                totals = balances(sales, gen)
                if totals[-1] >= -5e-7 and totals[1] >= gas_initial:
                    candidate = status, sales, gen, totals
                    break
            if candidate is None:
                raise RuntimeError(f'No feasible solution for week {t}')

        status, sales, gen, totals = candidate
        fuel, gas, zg, zp, sp, contrib, profit, _ = totals
        for tau in range(1, t + 1):
            put('FG', tau, t, gas - gas_initial if tau == cheapest else 0.0)
            put('YG', tau, t, gas if tau >= cheapest else gas_initial)
            for e in range(2):
                trade = sales[e] if tau == t else 0.0
                hold = old[e] + trade
                idx = (tau, t, e + 1)
                put('FP_long', *idx, 0.0)
                put('FP_short', *idx, trade)
                put('YP_long', *idx, 0.0)
                put('YP_short', *idx, hold)
                put('FP', *idx, -trade)
                put('YP', *idx, -hold)
        put('ZG', t, zg)
        for e, cost in enumerate(zp, 1):
            put('ZP', t, e, cost)
        for j in range(n):
            k = j + 1
            put('U', 1, t, k, status[j])
            put('G', 1, t, k, gen[j])
            put('TG', t, k, gen[j])
            put('SP', t, k, sp[j])
            put('gas_use', t, k, fuel[j])
            put('coal_use', t, k, 0.0)
            put('nuclear_use', t, k, 0.0)
            put('C', t, k, zg / n)
            put('contribution', t, k, contrib[j])
        put('profit', t, profit)
        profits.append(profit)

    result = {
        'problem_id': 'P0169',
        'schema_version': 'benchmark.template.v1',
        'instance_sha256': '79c31eca27e610abfd6a6d5ac4d0927ff45823349e83ac0db4a2bc9b463ce595',
        'objective': math.fsum(profits),
        'decisions': decisions,
    }
    with open(sys.argv[2], 'w', encoding='utf-8') as stream:
        json.dump(result, stream, allow_nan=False, indent=2)
        stream.write('\n')


if __name__ == '__main__':
    main()
