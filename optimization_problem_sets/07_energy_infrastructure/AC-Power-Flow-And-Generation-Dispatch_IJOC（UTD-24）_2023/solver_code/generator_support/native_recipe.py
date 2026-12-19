#!/usr/bin/env python3
"""04_instance_generator.py: deterministic, standard-library-only AC-OPF data.

Usage: python 04_instance_generator.py --output-dir DIR --seed BASE_SEED
No optimizer, external data, or reference-angle constraint is required.
"""
import argparse
import json
import math
import os
from pathlib import Path
import random

BUS_FIELDS = ('bus_active_demand', 'bus_reactive_demand', 'bus_shunt_g',
              'bus_shunt_h', 'voltage_magnitude_lower', 'voltage_magnitude_upper')
GEN_FIELDS = ('active_generation_lower', 'active_generation_upper',
              'reactive_generation_lower', 'reactive_generation_upper',
              'generation_cost_quadratic', 'generation_cost_linear',
              'generation_cost_constant')
BRANCH_FIELDS = ('branch_G', 'branch_B', 'branch_thermal_limit',
                 'branch_angle_coefficient_lower', 'branch_angle_coefficient_upper')
ENDPOINT_FIELDS = ('branch_first_endpoint', 'branch_second_endpoint')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(data, witness):
    """Evaluate every canonical constraint, with the solver's exact signs."""
    buses, generators, branches = (data[x] for x in ('B', 'U', 'L'))
    for members in (buses, generators, branches):
        require(len(members) == len(set(members)), 'Duplicate index')
    require(set(generators) <= set(buses), 'Invalid generator set')
    stats = {}
    for fields, members in ((BUS_FIELDS, buses), (GEN_FIELDS, generators),
                            (BRANCH_FIELDS, branches)):
        for name in fields:
            values = data[name]
            require(set(values) == set(members), 'Wrong dimension: ' + name)
            v = list(values.values())
            require(all(math.isfinite(x) for x in v), 'Nonfinite data')
            stats[name] = {'min': min(v), 'max': max(v),
                           'nonzero_count': sum(x != 0 for x in v),
                           'distinct_count': len(set(v))}
    for name in ENDPOINT_FIELDS:
        require(set(data[name]) == set(branches), 'Wrong endpoint dimension')
        require(set(data[name].values()) <= set(buses), 'Unknown endpoint')
    require(all(x >= 0 for x in data['generation_cost_quadratic'].values()),
            'Negative quadratic cost')
    e, f, pg, qg, p, q = (witness[x] for x in ('e', 'f', 'pg', 'qg', 'p', 'q'))
    for name, members in (('e', buses), ('f', buses), ('pg', generators),
                          ('qg', generators), ('p', branches), ('q', branches)):
        require(set(witness[name]) == set(members), 'Wrong witness dimension')
        require(all(math.isfinite(x) for x in witness[name].values()), 'Bad witness')
    W = {k: e[k]**2 + f[k]**2 for k in buses}
    outgoing = {k: [] for k in buses}
    eq = []
    slack = []
    utilization = []
    for a in branches:
        k, l = data['branch_first_endpoint'][a], data['branch_second_endpoint'][a]
        outgoing[k].append(a)
        D = e[k]*e[l] + f[k]*f[l]
        N = e[l]*f[k] - e[k]*f[l]
        G, beta = data['branch_G'][a], data['branch_B'][a]
        eq.extend((p[a] - (-G*(W[k]-D) + beta*N),
                   q[a] - (beta*(W[k]-D) + G*N)))
        thermal_square = data['branch_thermal_limit'][a]**2
        slack.extend((thermal_square-p[a]**2-q[a]**2,
                      N-data['branch_angle_coefficient_lower'][a]*D,
                      data['branch_angle_coefficient_upper'][a]*D-N, D))
        utilization.append(math.hypot(p[a], q[a])/abs(data['branch_thermal_limit'][a]))
    for k in buses:
        eq.extend((pg.get(k, 0)-data['bus_active_demand'][k]
                   -data['bus_shunt_g'][k]*W[k]-sum(p[a] for a in outgoing[k]),
                   qg.get(k, 0)-data['bus_reactive_demand'][k]
                   +data['bus_shunt_h'][k]*W[k]-sum(q[a] for a in outgoing[k])))
        slack.extend((W[k]-data['voltage_magnitude_lower'][k]**2,
                      data['voltage_magnitude_upper'][k]**2-W[k]))
    for k in generators:
        for family, prefix in ((pg, 'active'), (qg, 'reactive')):
            lo = data[prefix+'_generation_lower'][k]
            hi = data[prefix+'_generation_upper'][k]
            require(lo <= hi, 'Unordered selected generation bounds')
            slack.extend((family[k]-lo, hi-family[k]))
    max_residual = max(map(abs, eq))
    min_slack = min(slack)
    require(max_residual <= 1e-10 and min_slack >= -1e-10, 'Infeasible witness')
    objective = sum(data['generation_cost_quadratic'][k]*pg[k]**2
                    +data['generation_cost_linear'][k]*pg[k]
                    +data['generation_cost_constant'][k] for k in generators)
    # Absolute objective bound valid over every generator box, not just witness.
    bound = 0.0
    for k in generators:
        m = max(abs(data['active_generation_lower'][k]),
                abs(data['active_generation_upper'][k]))
        bound += (abs(data['generation_cost_quadratic'][k])*m*m
                  +abs(data['generation_cost_linear'][k])*m
                  +abs(data['generation_cost_constant'][k]))
    require(math.isfinite(bound) and math.isfinite(objective), 'Nonfinite objective')
    require(objective > 0 and all(data['generation_cost_quadratic'][k] > 0
                                for k in generators), 'Degenerate objective')
    return {'explicit_feasible_witness_constructed': True,
            'explicit_feasible_witness_numerically_checked': True,
            'max_absolute_equality_residual': max_residual,
            'minimum_inequality_slack': min_slack,
            'checked_equality_count': len(eq), 'checked_inequality_count': len(slack),
            'witness_objective': objective,
            'maximum_witness_thermal_utilization': max(utilization),
            'finite_objective_boundedness_argument_checked': True,
            'absolute_objective_bound_on_generation_boxes': bound,
            'boundedness_evidence': 'All generator boxes are finite and ordered. Squared voltage upper bounds bound both coordinates; finite thermal limits bound both flows. The feasible set is closed and bounded, and the polynomial objective is finite and continuous.',
            'parameter_statistics': stats,
            'dimensions': {'buses': len(buses), 'generators': len(generators),
                           'directed_branches': len(branches),
                           'variables': 2*len(generators)+2*len(buses)+2*len(branches)}}


def generate(instance_id, size, count, seed, ordinal):
    rng = random.Random(seed)
    buses = ['b%04d' % i for i in range(count)]
    # Connected ring plus a random matching of non-ring chords. Every physical
    # line has two directed indices, so outgoing balances account for both ends.
    edges = {tuple(sorted((i, (i+1) % count))) for i in range(count)}
    perm = list(range(count))
    rng.shuffle(perm)
    for i in range(0, count-1, 2):
        edges.add(tuple(sorted((perm[i], perm[i+1]))))
    data = {'B': buses, 'U': list(buses), 'L': []}
    for name in BUS_FIELDS + GEN_FIELDS + BRANCH_FIELDS + ENDPOINT_FIELDS:
        data[name] = {}
    intensity = 1.0 + 0.025*ordinal
    for k in buses:
        values = {
            'bus_active_demand': rng.uniform(0.32, 0.65)*intensity,
            'bus_reactive_demand': rng.uniform(0.08, 0.25)*intensity,
            'bus_shunt_g': rng.uniform(0.002, 0.012),
            'bus_shunt_h': rng.uniform(0.002, 0.015),
            'voltage_magnitude_lower': rng.uniform(0.94, 0.97),
            'voltage_magnitude_upper': rng.uniform(1.03, 1.06),
            'active_generation_lower': 0.0,
            'active_generation_upper': rng.uniform(1.05, 1.55),
            'reactive_generation_lower': -rng.uniform(0.35, 0.60),
            'reactive_generation_upper': rng.uniform(0.50, 0.80),
            'generation_cost_quadratic': rng.uniform(0.15, 0.75),
            'generation_cost_linear': rng.uniform(0.8, 3.8),
            'generation_cost_constant': rng.uniform(0.02, 0.15)}
        for name, value in values.items():
            data[name][k] = value
    line_data = []
    for i, j in sorted(edges):
        resistance, reactance = rng.uniform(0.015, 0.045), rng.uniform(0.12, 0.25)
        denominator = resistance**2 + reactance**2
        G, beta = -resistance/denominator, reactance/denominator
        limit = rng.uniform(0.16, 0.38)
        angle = rng.uniform(0.08, 0.18)
        line_data.append({'endpoints': [buses[i], buses[j]],
                          'resistance': resistance, 'reactance': reactance,
                          'angle_limit_radians': angle})
        for k, l in ((buses[i], buses[j]), (buses[j], buses[i])):
            a = 'a%05d' % len(data['L'])
            data['L'].append(a)
            for name, value in (('branch_first_endpoint', k), ('branch_second_endpoint', l),
                                ('branch_G', G), ('branch_B', beta),
                                ('branch_thermal_limit', limit),
                                ('branch_angle_coefficient_lower', -math.tan(angle)),
                                ('branch_angle_coefficient_upper', math.tan(angle))):
                data[name][a] = value
    # All parameters are now fixed. Construct an operating point without
    # altering demands, topology, limits, coefficients, or the model.
    witness = {name: {} for name in ('e', 'f', 'pg', 'qg', 'p', 'q')}
    W = {}
    for k in buses:
        magnitude, angle = rng.uniform(0.998, 1.002), rng.uniform(-0.003, 0.003)
        witness['e'][k] = magnitude*math.cos(angle)
        witness['f'][k] = magnitude*math.sin(angle)
        W[k] = witness['e'][k]**2 + witness['f'][k]**2
        witness['pg'][k] = data['bus_active_demand'][k]+data['bus_shunt_g'][k]*W[k]
        witness['qg'][k] = data['bus_reactive_demand'][k]-data['bus_shunt_h'][k]*W[k]
    e, f = witness['e'], witness['f']
    for a in data['L']:
        k, l = data['branch_first_endpoint'][a], data['branch_second_endpoint'][a]
        D, N = e[k]*e[l]+f[k]*f[l], e[l]*f[k]-e[k]*f[l]
        G, beta = data['branch_G'][a], data['branch_B'][a]
        witness['p'][a] = -G*(W[k]-D)+beta*N
        witness['q'][a] = beta*(W[k]-D)+G*N
        witness['pg'][k] += witness['p'][a]
        witness['qg'][k] += witness['q'][a]
    checks = validate(data, witness)
    checks.update({
        'formulation_choice': 'No experimental specialization supplied; complete exact rectangular nonconvex QCQP, with no added reference-angle or other constraints.',
        'assumptions': 'Synthetic per-unit distributed-generation network: U=B is an allowed generator choice, enabling independent primary positive demands and a directly checked dispatch witness. Nonnegative active lower bounds represent generation rather than consumption. All other scalar data vary. A connected ring and random chords have maximum physical degree three; opposite directed arcs represent each line end, not duplicate constraints.',
        'coefficient_derivation': 'For positive resistance r and reactance x, G=-r/(r^2+x^2), B=x/(r^2+x^2), matching the supplied flow signs. Angle coefficients are +/-tan(selected angle limit).',
        'generation_order': 'Topology, impedances, demands, shunts, generator costs and limits, voltage limits and line limits precede witness construction. No parameter is repaired using the witness.',
        'nontriviality': 'Positive heterogeneous demands and costs, nonzero line admittances and shunts, and finite transfer limits create dispatch and voltage tradeoffs. All buses and physical lines participate in the connected network. No optimality or active-set claim is made.'})
    data['metadata'] = {'instance_id': instance_id, 'size': size,
                        'scale': count+len(data['L']), 'seed': seed, 'generator': 'code',
                        'generation_validation': checks,
                        'primary_line_data': line_data, 'feasible_witness': witness}
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', required=True)
    parser.add_argument('--seed', required=True, type=int)
    args = parser.parse_args()
    plan = [('small', [5, 8, 12]), ('medium', [20, 30, 44, 60]),
            ('large', [90, 130, 180])]
    instances = []
    for size, counts in plan:
        for i, count in enumerate(counts, 1):
            ordinal = len(instances)
            instances.append(generate('%s_%02d' % (size, i), size, count,
                                      args.seed+ordinal, ordinal))
    scales = [d['metadata']['scale'] for d in instances]
    require(len(instances) == 10 and all(a < b for a, b in zip(scales, scales[1:])),
            'Invalid output ordering')
    directory = Path(args.output_dir)
    directory.mkdir(parents=True, exist_ok=True)
    expected = {d['metadata']['instance_id']+'.json' for d in instances}
    unexpected = [p.name for p in directory.glob('*.json') if p.name not in expected]
    require(not unexpected, 'Output directory contains unrelated JSON files: '+repr(unexpected))
    for data in instances:
        text = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+'\n'
        # Check the exact serialized numeric data as well.
        restored = json.loads(text)
        validate(restored, restored['metadata']['feasible_witness'])
        path = directory/(data['metadata']['instance_id']+'.json')
        temporary = path.with_suffix('.json.tmp')
        temporary.write_text(text, encoding='utf-8')
        os.replace(temporary, path)
    require(len(list(directory.glob('*.json'))) == 10, 'Expected ten JSON files')


if __name__ == '__main__':
    main()
