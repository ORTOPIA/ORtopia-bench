import itertools
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = started + seconds - min(3.0, max(0.15, seconds * 0.08))
    for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'BLIS_NUM_THREADS'):
        os.environ[key] = '1'

    import numpy as np
    from scipy.optimize import OptimizeWarning, linprog

    warnings.filterwarnings('ignore', message='Unrecognized options detected.*', category=OptimizeWarning)

    with open(sys.argv[1], encoding='utf-8') as source:
        instance = json.load(source)
    output = sys.argv[2]

    def number(value):
        return float(Fraction(str(value)))

    buses = list(instance['demand'])
    generators = list(instance['generators'])
    lines = list(instance['lines'])
    bus_index = {name: i for i, name in enumerate(buses)}
    ng, nb, nl = len(generators), len(buses), len(lines)
    shed_start = ng
    angle_start = ng + nb
    flow_start = ng + 2 * nb
    size = flow_start + nl
    angle_abs = number(instance['angle_abs'])
    angle_scale = 1000.0
    demand = np.array([number(instance['demand'][b]) for b in buses])
    cost = np.zeros(size)
    balance = np.zeros((nb, size))
    bounds = []
    for i, name in enumerate(generators):
        g = instance['generators'][name]
        previous = number(g['prev'])
        ramp = number(g['ramp'])
        bounds.append((max(0.0, number(g['lo']), previous - ramp),
                       min(number(g['hi']), previous + ramp)))
        balance[bus_index[g['bus']], i] = 1.0
        cost[i] = number(g['cost'])
    for i in range(nb):
        balance[i, shed_start + i] = 1.0
        cost[shed_start + i] = number(instance['shed_cost'])
    bounds.extend([(0.0, None)] * nb)
    bounds.extend([(-angle_scale * angle_abs, angle_scale * angle_abs)] * nb)

    dc = np.zeros((nl, size))
    endpoints, susceptance, flow_bounds, nominal, peak = [], [], [], [], []
    usable = []
    for i, name in enumerate(lines):
        line = instance['lines'][name]
        a, b = bus_index[line['a']], bus_index[line['b']]
        B = number(line['B'])
        nom, pk = number(line['nom']), number(line['peak'])
        # The two rating intervals are nested. Their union uses the larger rating.
        rating = max(nom, pk)
        lo, hi = max(number(line['lo']), -rating), min(number(line['hi']), rating)
        if B == 0:
            lo, hi = max(lo, 0.0), min(hi, 0.0)
        endpoints.append((a, b))
        susceptance.append(B)
        nominal.append(nom)
        peak.append(pk)
        flow_bounds.append((lo, hi))
        if int(line['availability']) and lo <= hi:
            usable.append(i)
        j = flow_start + i
        balance[a, j] += 1.0
        balance[b, j] -= 1.0
        if B != 0:
            dc[i, angle_start + a] += 1.0
            dc[i, angle_start + b] -= 1.0
            dc[i, j] = -angle_scale / B
        else:
            dc[i, j] = 1.0

    # Any omitted line has zero flow. Its switching inequality then holds
    # throughout the supplied angle box, so it requires no extra LP row.
    # A bridge can be added with zero flow if that flow is allowed and every
    # simple path's angle drop is bounded by the angle box width. Angles on
    # the two sides can be shifted to match at the bridge before recentering.
    # Zero-susceptance lines impose no angle difference and are excluded here.
    angle_edges = [i for i in usable if susceptance[i] != 0]
    drop_bound = math.fsum(max(abs(v) for v in flow_bounds[i]) / abs(susceptance[i])
                          for i in angle_edges)
    forced = set()
    if drop_bound < 2.0 * angle_abs - 1e-10:
        adjacency = [[] for _ in buses]
        for i in angle_edges:
            a, b = endpoints[i]
            adjacency[a].append((b, i))
            adjacency[b].append((a, i))
        for i in angle_edges:
            lo, hi = flow_bounds[i]
            if not lo <= 0.0 <= hi:
                continue
            a, b = endpoints[i]
            seen, pending = {a}, [a]
            while pending and b not in seen:
                u = pending.pop()
                for v, edge in adjacency[u]:
                    if edge != i and v not in seen:
                        seen.add(v)
                        pending.append(v)
            if b not in seen:
                forced.add(i)
    choices = [i for i in usable if i not in forced]

    def solve(aeq, beq, line_bounds):
        return linprog(cost, A_eq=aeq, b_eq=beq, bounds=bounds + line_bounds,
                       method='highs-ds', options={
                           'time_limit': max(0.05, deadline - time.monotonic()),
                           'primal_feasibility_tolerance': 1e-9,
                           'dual_feasibility_tolerance': 1e-9,
                           'threads': 1,
                       })

    def save(x, closed):
        p = {name: float(x[i]) for i, name in enumerate(generators)}
        delta = {name: float(x[shed_start + i]) for i, name in enumerate(buses)}
        theta = {name: float(x[angle_start + i]) / angle_scale for i, name in enumerate(buses)}
        f = {name: float(x[flow_start + i]) if i in closed else 0.0
             for i, name in enumerate(lines)}
        overload = {name: int(abs(f[name]) > nominal[i] and peak[i] > nominal[i])
                    for i, name in enumerate(lines)}
        objective = math.fsum(float(cost[i]) * p[name] for i, name in enumerate(generators))
        objective += number(instance['shed_cost']) * math.fsum(delta.values())
        result = {
            'problem_id': 'P0201',
            'schema_version': 'benchmark.template.v1',
            'instance_sha256': '570ede208ca20d723469446bcc91885c6210972dc1f1d44d377c0aa51983a7e0',
            'objective': objective,
            'decisions': {
                'p': p, 'delta': delta, 'theta': theta, 'f': f,
                'open': [name for i, name in enumerate(lines) if i not in closed],
                'overload': overload,
            },
        }
        temp = output + '.tmp'
        with open(temp, 'w', encoding='utf-8') as handle:
            json.dump(result, handle, ensure_ascii=False, allow_nan=False, indent=2)
            handle.write('\n')
        os.replace(temp, output)
        return objective

    # Relax the DC equations to obtain a lower bound valid for every topology.
    usable_set = set(usable)
    relaxed_bounds = [(min(0.0, flow_bounds[i][0]), max(0.0, flow_bounds[i][1]))
                      if i in usable_set else (0.0, 0.0) for i in range(nl)]
    relaxed = solve(balance, demand, relaxed_bounds)
    lower_bound = float(relaxed.fun) if relaxed.success else -math.inf

    best = math.inf
    for number_open in range(len(choices) + 1):
        for opened in itertools.combinations(choices, number_open):
            if time.monotonic() >= deadline and math.isfinite(best):
                return
            closed = usable_set.difference(opened)
            indices = sorted(closed)
            eq = np.vstack((balance, dc[indices]))
            rhs = np.concatenate((demand, np.zeros(len(indices))))
            limits = [flow_bounds[i] if i in closed else (0.0, 0.0) for i in range(nl)]
            result = solve(eq, rhs, limits)
            if result.success and result.fun < best - 1e-8:
                best = save(result.x, closed)
                if best <= lower_bound + 1e-7:
                    return
    if not math.isfinite(best):
        raise RuntimeError('No feasible dispatch found')


if __name__ == '__main__':
    main()
