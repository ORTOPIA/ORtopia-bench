"""Direct polar row evaluation. No solver/generator imports, auxiliary-row reuse or optimization.

Supports arbitrary nonempty K. A selected, explicitly recorded interpretation is required
for the otherwise unbound objective and endpoint notation. Physical amendments are explicit.
Quality tests are separate dataset acceptance checks, NOT constraints of the mathematical model.
"""
import argparse
import json
import math
from pathlib import Path


def number(x):
    if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(x):
        raise ValueError('Expected a finite real number')
    return float(x)


def evaluate_cost(function, x):
    encoding = function['encoding']
    if encoding['format'] == 'piecewise_linear_v1':
        points = [(number(a), number(b)) for a, b in encoding['points']]
        if len(points) < 2 or any(a[0] >= b[0] for a, b in zip(points, points[1:])):
            raise ValueError('PWL knots must be finite and strictly increasing')
        if x < points[0][0] or x > points[-1][0]:
            if encoding.get('outside_domain') != 'linear_extrapolation':
                raise ValueError('Cost evaluation outside its explicit domain')
        i = next((i for i in range(len(points)-1) if x <= points[i+1][0]), len(points)-2)
        a, b = points[i], points[i+1]
        return a[1] + (b[1]-a[1])*(x-a[0])/(b[0]-a[0])
    if encoding['format'] != 'exact_expression_tree_v1':
        raise ValueError('Unsupported exact cost encoding; no substituted polynomial')
    def visit(node):
        if isinstance(node, (int, float)):
            return number(node)
        op = node.get('op', node.get('type'))
        if op == 'var':
            return x
        if op == 'const':
            return number(node['value'])
        if op == 'pow':
            return visit(node['base']) ** visit(node['exponent'])
        args = [visit(a) for a in node['args']]
        if op == 'add': return sum(args)
        if op == 'mul': return math.prod(args)
        if op == 'sub': return args[0] - args[1]
        if op == 'div': return args[0] / args[1]
        if op == 'neg': return -args[0]
        if op == 'abs': return abs(args[0])
        if op == 'exp': return math.exp(args[0])
        if op == 'log': return math.log(args[0])
        if op == 'max': return max(args)
        if op == 'min': return min(args)
        raise ValueError('Unsupported exact arithmetic node: ' + str(op))
    return number(visit(encoding['root']))


def network_indices(data):
    N=data['sets']['N'];gb=data['connections']['generator_bus'];eo=data['connections']['line_origin'];ed=data['connections']['line_destination']
    result={}
    for t in ['0']+data['sets']['K']:
        generators=data['online']['generators'][t];lines=data['online']['lines'][t]
        generation={n:[] for n in N};incident={n:[] for n in N}
        for g in generators:generation[gb[g]].append(g)
        for e in lines:incident[eo[e]].append((e,0));incident[ed[e]].append((e,2))
        result[t]=dict(g=set(generators),e=set(lines),buses={gb[g] for g in generators},generation=generation,incident=incident)
    return result


def validate(data,states,semantics,tolerance=1e-7,calibrating=False,omit_rows=(),scope=None,indices=None):
    N, G, E, K = (data['sets'][x] for x in ('N', 'G', 'E', 'K'))
    if not K or '0' in K or len(set(K)) != len(K):
        raise ValueError('K must be finite, nonempty, distinct, and exclude 0')
    T = ['0'] + K
    if data['derived']['K0'] != T or set(states) != set(T):
        raise ValueError('Missing or additional condition: every base/contingency state is required')
    if semantics['objective'] != 'base_plus_mean_all_contingencies':
        raise ValueError('The printed unbound objective cannot be guessed by the checker')
    rows, failures, maxima = 0, [], {}
    omitted = {}
    omit_rows = set(omit_rows)
    quality = {}
    gb = data['connections']['generator_bus']
    eo, ed = data['connections']['line_origin'], data['connections']['line_destination']

    def row(name, lhs, rhs, sense='eq'):
        nonlocal rows
        lhs, rhs = number(lhs), number(rhs)
        violation = abs(lhs-rhs) if sense == 'eq' else max(0.0, lhs-rhs)
        rows += 1
        if name in omit_rows:
            omitted[name] = {'violation': violation, 'lhs': lhs, 'rhs': rhs}
            return
        family = name.split('/')[0]
        maxima[family] = max(maxima.get(family, 0.0), violation)
        if violation > tolerance:
            failures.append({'row': name, 'violation': violation, 'lhs': lhs, 'rhs': rhs})

    def interval(label, x, lo, hi):
        row(label+'/lower', lo, x, 'le')
        row(label+'/upper', x, hi, 'le')

    if indices is None:indices=network_indices(data)
    total_cost = 0.0 if scope is not None else sum(evaluate_cost(data['costs']['generation'][g], states['0']['p'][g]) for g in G)
    for t in (T if scope is None else scope):
        nodes,generators,lines=(N,G,E) if scope is None else scope[t]
        z=states[t]
        online_g, online_e = data['online']['generators'][t], data['online']['lines'][t]
        if scope is None and (not set(online_g) <= set(G) or not set(online_e) <= set(E)):
            raise ValueError('Unknown online element')
        if scope is None and t == '0' and (set(online_g) != set(G) or set(online_e) != set(E)):
            raise ValueError('All equipment must be present in the base state')
        weight = 1.0 if t == '0' else 1.0/len(K)
        row('reference_angle/'+t, z['theta'][data['reference_bus']], 0)
        for n in nodes:
            r = data['limits']['voltage'][n]
            lo, hi = ('lower', 'upper') if t == '0' else ('emergency_lower', 'emergency_upper')
            interval('voltage/'+n+'/'+t, z['v'][n], r[lo], r[hi])
            if not calibrating:
                r = data['limits']['shunt'][n]
                interval('shunt/'+n+'/'+t, z['b'][n], r['lower'], r['upper'])
        for g in generators:
            if g not in indices[t]['g']:
                row('eq13_p/'+g+'/'+t, z['p'][g], 0)
                row('eq13_q/'+g+'/'+t, z['q'][g], 0)
            if not calibrating and (g in indices[t]['g'] or semantics['generator_bounds_domain'] == 'all_generators'):
                r = data['limits']['generation'][g]
                interval('eq6_p/'+g+'/'+t, z['p'][g], r['active_lower'], r['active_upper'])
                interval('eq6_q/'+g+'/'+t, z['q'][g], r['reactive_lower'], r['reactive_upper'])
        if t != '0':
            for n in (indices[t]['buses'] if scope is None else (n for n in nodes if n in indices[t]['buses'])):
                row('nu_plus_nonnegative/'+n+'/'+t, 0, z['nu_plus'][n], 'le')
                row('nu_minus_nonnegative/'+n+'/'+t, 0, z['nu_minus'][n], 'le')
                if semantics['include_eq7']:
                    row('eq7/'+n+'/'+t, z['nu_plus'][n]-z['nu_minus'][n], z['v'][n]-states['0']['v'][n])
            for g in (online_g if scope is None else (g for g in generators if g in indices[t]['g'])):
                row('eq10/'+g+'/'+t, z['rho_plus'][g]-z['rho_minus'][g],
                    z['p'][g]-(states['0']['p'][g]+semantics['droop_sign']*data['droop'][g]*z['delta']))
                for name in ('rho_plus', 'rho_minus'):
                    row(name+'_nonnegative/'+g+'/'+t, 0, z[name][g], 'le')
                if not calibrating:
                    r = data['limits']['generation'][g]
                    pairs = [(8, z['nu_minus'][gb[g]], r['reactive_upper']-z['q'][g]),
                             (9, z['nu_plus'][gb[g]], z['q'][g]-r['reactive_lower']),
                             (11, z['rho_minus'][g], r['active_upper']-z['p'][g]),
                             (12, z['rho_plus'][g], z['p'][g]-r['active_lower'])]
                    for eq, a, b in pairs:
                        row('eq'+str(eq)+'_factor/'+g+'/'+t, 0, b, 'le')
                        row('eq'+str(eq)+'_product/'+g+'/'+t, a*b, 0)
                elif any(abs(z[name][g]) > tolerance for name in ('rho_plus', 'rho_minus')):
                    raise ValueError('Calibrating a saturated witness requires predeclared bound targets')
        currents = []
        for e in lines:
            a, b = eo[e], ed[e]
            vi, vj = z['v'][a], z['v'][b]
            delta = z['theta'][a]-z['theta'][b]
            r = data['line_admittance'][e]
            ge, be, ch = (r[k] for k in ('conductance', 'susceptance', 'charging_susceptance'))
            cc, ss = vi*vj*math.cos(delta), vi*vj*math.sin(delta)
            expected = [ge*vi**semantics['active_self_power']-ge*cc-be*ss,
                        -(be+ch/2)*vi*vi+be*cc-ge*ss,
                        ge*vj**semantics['active_self_power']-ge*cc+be*ss,
                        -(be+ch/2)*vj*vj+be*cc+ge*ss]
            if e in indices[t]['e'] or semantics['flow_domain'] == 'all_lines':
                for i, expected_value in enumerate(expected):
                    row('eq'+str(15+i)+'/'+e+'/'+t, z['flow'][e][i], expected_value)
            if e not in indices[t]['e']:
                for i, value in enumerate(z['flow'][e]):
                    row('eq19/'+e+'/'+t+'/'+str(i), value, 0)
                continue
            for side, n, offset in [(0, a, 0), (1, b, 2)]:
                apparent = math.hypot(z['flow'][e][offset], z['flow'][e][offset+1])
                currents.append(apparent/number(z['v'][n]))
                if not calibrating:
                    rating = data['limits']['line_rating'][e]['normal' if t == '0' else 'emergency']
                    slack = z['overload'][e][side]
                    row('overload_nonnegative/'+e+'/'+t+'/'+str(side), 0, slack, 'le')
                    row(('eq20' if t == '0' else 'eq21')+'/'+e+'/'+t+'/'+str(side), apparent, rating*z['v'][n]+slack, 'le')
                    if scope is None:total_cost += weight*evaluate_cost(data['costs']['overload'][e], slack)
        for n in nodes:
            active=sum(z['p'][g] for g in indices[t]['generation'][n])-data['loads'][n]['active']
            reactive=sum(z['q'][g] for g in indices[t]['generation'][n])-data['loads'][n]['reactive']+z['b'][n]*z['v'][n]**2
            for e,offset in indices[t]['incident'][n]:
                active-=z['flow'][e][offset]
                reactive-=z['flow'][e][offset+1]
            row('eq22/'+n+'/'+t, active, z['sigma_P'][n])
            row('eq23/'+n+'/'+t, reactive, z['sigma_Q'][n])
            if scope is None:total_cost += weight*(evaluate_cost(data['costs']['imbalance'][n]['active'], z['sigma_P'][n])+
                                  evaluate_cost(data['costs']['imbalance'][n]['reactive'], z['sigma_Q'][n]))
        if scope is not None:continue
        demand = sum(data['loads'][n]['active'] for n in N)
        quality[t] = {'load': demand, 'generation': sum(z['p'][g] for g in online_g),
                      'absolute_active_imbalance': sum(abs(z['sigma_P'][n]) for n in N),
                      'absolute_reactive_imbalance': sum(abs(z['sigma_Q'][n]) for n in N),
                      'max_current': max(currents, default=0),
                      'voltage_spread': max(z['v'].values())-min(z['v'].values()),
                      'angle_spread': max(z['theta'].values())-min(z['theta'].values())}
    return {'passed': not failures, 'rows_checked': rows, 'maximum_violation': max(maxima.values(), default=0),
            'family_maxima': maxima, 'violations': failures, 'objective': total_cost if scope is None else None,
            'quality_separate_from_model_constraints': quality, 'all_conditions_checked': T,
            'calibrating': calibrating, 'omitted_for_counterexample_only': omitted,
            'unmatched_omissions': sorted(omit_rows-set(omitted))}


def states_from_solver_result(data, solution):
    """Read original decisions from a native result; never use its claimed residuals."""
    if solution.get('objective_value') is None:
        raise ValueError('Native result contains no reported incumbent')
    values = solution['variables']
    if solution.get('decision_encoding')=='original_polar_states_by_condition_v1':
        from polar_state_submission import read_states
        return read_states(data,values)
    groups = {name: {tuple(row['indices']): number(row['value']) for row in rows}
              for name, rows in values.items()}
    states = {}
    N,G,E,K = (data['sets'][key] for key in ('N','G','E','K'))
    for t in ['0']+K:
        z = {key: {n: groups[group][n,t] for n in N}
             for key,group in [('v','v'),('theta','theta'),('b','b'),('sigma_P','sigma_P'),('sigma_Q','sigma_Q')]}
        z['p'] = {g: groups['p_generator'][g,t] for g in G}
        z['q'] = {g: groups['q_generator'][g,t] for g in G}
        z['flow'] = {e: [groups[name][e,t] for name in ('p_origin','q_origin','p_destination','q_destination')] for e in E}
        z['overload'] = {e: [groups['sigma_origin'][e,t],groups['sigma_destination'][e,t]] for e in data['online']['lines'][t]}
        if t != '0':
            z['delta'] = groups['delta'][t,]
            for name in ('rho_plus','rho_minus'):
                z[name] = {g: groups[name][g,t] for g in data['online']['generators'][t]}
            buses = {data['connections']['generator_bus'][g] for g in data['online']['generators'][t]}
            for name in ('nu_plus','nu_minus'):
                z[name] = {n: groups[name][n,t] for n in buses}
        states[t] = z
    return states
