"""Calibrate synthetic polar networks against a joint witness for every contingency."""

import hashlib
import json
import copy
import math
import random


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':'), allow_nan=False).encode('utf-8')


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def frozen_payload(data):
    """Topology, loads, electrical data, scenarios, cost and voltage envelopes stay frozen."""
    keys = ('sets', 'derived', 'online', 'connections', 'reference_bus', 'loads',
            'droop', 'line_admittance', 'costs')
    return {**{k: data[k] for k in keys}, 'voltage_envelopes': data['limits']['voltage']}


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


TIERS = {'small': (4, 3, 5, 2, 3), 'medium': (10, 6, 15, 4, 4), 'large': (20, 12, 32, 6, 3)}


def cost(linear, quadratic):
    v = {'op': 'var', 'name': 'x'}
    return {'definition': f'{linear}*x+{quadratic}*x^2', 'domain': 'real',
            'encoding': {'format': 'exact_expression_tree_v1', 'root': {'op': 'add', 'args': [
                {'op': 'mul', 'args': [linear, v]},
                {'op': 'mul', 'args': [quadratic, {'op': 'pow', 'base': v, 'exponent': 2}]}]}}}


def freeze_base(size, ordinal, seed, resolution):
    n, g, e, k, count = TIERS[size]
    if not 1 <= ordinal <= count: raise ValueError('Ordinal outside 3/4/3 plan')
    rng = random.Random(seed)
    N, G, E, K = ([f'{prefix}{i:02d}' for i in range(count)] for prefix, count in [('n', n), ('g', g), ('e', e), ('k', k)])
    T = ['0']+K
    order = rng.sample(N, n)
    edges = [(order[i], order[(i+1) % n]) for i in range(n)]
    used = {frozenset(pair) for pair in edges}
    chords = [(a, b) for i, a in enumerate(N) for b in N[i+1:] if frozenset((a,b)) not in used]
    rng.shuffle(chords)
    edges += chords[:e-n]
    eo, ed = dict(zip(E, [a for a,b in edges])), dict(zip(E, [b for a,b in edges]))
    gb = {x: order[i*n//g] for i,x in enumerate(G)}
    lg, le = rng.sample(G, (k+1)//2), [rng.choice(E[:n])]+rng.sample(E[n:], k//2-1)
    outages = [(('generator', lg[i//2]) if i % 2 == 0 else ('line', le[i//2])) for i in range(k)]
    og, oe = {'0': G[:]}, {'0': E[:]}
    for t, (kind, element) in zip(K, outages):
        og[t] = [x for x in G if not(kind == 'generator' and x == element)]
        oe[t] = [x for x in E if not(kind == 'line' and x == element)]
    d = {'sets': {'N': N, 'G': G, 'E': E, 'K': K},
         'derived': {'K0': T, 'contingency_count': k, 'terminal_voltage': {
             side: {x: {t: f'v[{mapping[x]},{t}]' for t in T} for x in E}
             for side,mapping in [('origin',eo),('destination',ed)]}},
         'online': {'generators': og, 'lines': oe},
         'connections': {'generator_bus': gb, 'line_origin': eo, 'line_destination': ed},
         'reference_bus': N[0],
         'loads': {x: {'active': rng.uniform(.04,.08), 'reactive': rng.uniform(.008,.025)} for x in N},
         'droop': {x: rng.uniform(.65,1.25) for x in G},
         'line_admittance': {x: {'conductance': rng.uniform(.025,.075), 'susceptance': -rng.uniform(1.2,2),
                                'charging_susceptance': rng.uniform(.002,.012)} for x in E},
         'limits': {'voltage': {x: {'lower': .95, 'upper': 1.05, 'emergency_lower': .93,
                                   'emergency_upper': 1.07} for x in N},
                    'generation': {}, 'shunt': {}, 'line_rating': {}},
         'costs': {'generation': {x: cost(rng.uniform(.5,2),rng.uniform(.15,.8)) for x in G},
                   'overload': {x: cost(rng.uniform(15,45),0) for x in E},
                   'imbalance': {x: {'active': cost(0,rng.uniform(65,100)),
                                     'reactive': cost(0,rng.uniform(45,90))} for x in N}},
         'metadata': {'instance_id': f'{size}_{ordinal:02d}', 'size': size, 'seed': seed,
                      'scale': n, 'generator': 'code', 'model_contract_sha256': resolution['contract_sha256'],
                      'generation_stage': 'base_frozen_before_witness',
                      'scenario_outages': dict(zip(K,[{'type':a,'equipment':b} for a,b in outages])),
                      'source_status': 'synthetic_instance_not_paper_experiment'}}
    if n>=80:
        # Subdivide the same network demand over the finer bus grid before freezing primitives.
        for item in d['loads'].values():
            for kind in item:item[kind]*=20/n
    d['metadata']['frozen_primitive_sha256'] = digest(frozen_payload(d))
    return d


def linear_solve(a, b):
    if len(b)>=30:
        import numpy as np
        return np.linalg.solve(np.asarray(a),np.asarray(b)).tolist()
    m = [list(row)+[rhs] for row,rhs in zip(a,b)]
    n = len(b)
    for col in range(n):
        pivot = max(range(col,n),key=lambda i: abs(m[i][col]))
        if abs(m[pivot][col]) < 1e-12: raise ValueError('Singular Newton Jacobian; no data repair attempted')
        m[col],m[pivot] = m[pivot],m[col]
        scale = m[col][col]
        m[col] = [x/scale for x in m[col]]
        for i in range(n):
            if i != col:
                scale = m[i][col]
                m[i] = [x-scale*y for x,y in zip(m[i],m[col])]
    return [row[-1] for row in m]


def active_flow_newton(d, t, voltage, semantics):
    N, ref = d['sets']['N'], d['reference_bus']
    free = [n for n in N if n != ref]
    idx, columns = {n:i for i,n in enumerate(N)}, {n:i for i,n in enumerate(free)}
    weights = {n:0.0 for n in N}
    for g in d['online']['generators'][t]: weights[d['connections']['generator_bus'][g]] += d['droop'][g]
    x = [0.0]*len(free)+[sum(v['active'] for v in d['loads'].values())/sum(weights.values())]
    def residual(x, with_jacobian=False):
        theta = {ref:0.0, **dict(zip(free,x[:-1]))}
        r = [weights[n]*x[-1]-d['loads'][n]['active'] for n in N]
        jac = [[0.0]*len(N) for _ in N]
        for n in N: jac[idx[n]][-1] = weights[n]
        for e in d['online']['lines'][t]:
            a,b = d['connections']['line_origin'][e],d['connections']['line_destination'][e]
            ge,be = d['line_admittance'][e]['conductance'],d['line_admittance'][e]['susceptance']
            for i,j in ((a,b),(b,a)):
                angle = theta[i]-theta[j]
                product = voltage[i]*voltage[j]
                power = ge*voltage[i]**semantics['active_self_power']-ge*product*math.cos(angle)-be*product*math.sin(angle)
                derivative = ge*product*math.sin(angle)-be*product*math.cos(angle)
                r[idx[i]] -= power
                if i in columns: jac[idx[i]][columns[i]] -= derivative
                if j in columns: jac[idx[i]][columns[j]] += derivative
        return (r,jac) if with_jacobian else r
    for iteration in range(80):
        r,jac = residual(x,True)
        if max(map(abs,r)) < 1e-12: break
        step = linear_solve(jac,[-z for z in r])
        for power in range(22):
            alpha = 2**(-power)
            candidate = [z+alpha*dz for z,dz in zip(x,step)]
            if max(map(abs,residual(candidate))) < max(map(abs,r)):
                x = candidate
                break
        else: raise ValueError('Newton line search failed on frozen primitive data')
    if max(map(abs,residual(x))) > 1e-9 or x[-1] <= 0:
        raise ValueError('No satisfactory active-power equality witness')
    return {ref:0.0, **dict(zip(free,x[:-1]))},x[-1],iteration


def recompute(d, t, z, semantics, ratings=False):
    N,G,E = (d['sets'][x] for x in ('N','G','E'))
    z['flow'] = {}
    online=set(d['online']['lines'][t])
    for e in E:
        if e not in online and semantics['flow_domain'] == 'online_lines':
            z['flow'][e] = [0.0]*4
            continue
        a,b = d['connections']['line_origin'][e],d['connections']['line_destination'][e]
        vi,vj = z['v'][a],z['v'][b]
        angle = z['theta'][a]-z['theta'][b]
        r = d['line_admittance'][e]
        ge,be,ch = (r[x] for x in ('conductance','susceptance','charging_susceptance'))
        cc,ss = vi*vj*math.cos(angle),vi*vj*math.sin(angle)
        z['flow'][e] = [ge*vi**semantics['active_self_power']-ge*cc-be*ss,
                        -(be+ch/2)*vi*vi+be*cc-ge*ss,
                        ge*vj**semantics['active_self_power']-ge*cc+be*ss,
                        -(be+ch/2)*vj*vj+be*cc+ge*ss]
    z['sigma_P'] = {n:-d['loads'][n]['active'] for n in N}
    z['sigma_Q'] = {n:-d['loads'][n]['reactive']+z['b'][n]*z['v'][n]**2 for n in N}
    for g in d['online']['generators'][t]:
        n = d['connections']['generator_bus'][g]
        z['sigma_P'][n] += z['p'][g]
        z['sigma_Q'][n] += z['q'][g]
    for e in d['online']['lines'][t]:
        for n,i in [(d['connections']['line_origin'][e],0),(d['connections']['line_destination'][e],2)]:
            z['sigma_P'][n] -= z['flow'][e][i]
            z['sigma_Q'][n] -= z['flow'][e][i+1]
    if ratings:
        z['overload'] = {}
        for e in d['online']['lines'][t]:
            r = d['limits']['line_rating'][e]['normal' if t == '0' else 'emergency']
            z['overload'][e] = [max(0,math.hypot(*z['flow'][e][i:i+2])-r*z['v'][n])
                for n,i in [(d['connections']['line_origin'][e],0),(d['connections']['line_destination'][e],2)]]


def construct_witness(d, semantics, attempt=0):
    N,G,K = (d['sets'][x] for x in ('N','G','K'))
    rng = random.Random(d['metadata']['seed']+717+7919*attempt)
    # Diverse voltages are witness decisions, not extra constraints in the final problem.
    voltage = {n:rng.uniform(.978,1.022) for n in N}
    if len(N)>=80:
        # Choose an admissible voltage reference that exercises the frozen outage corridors.
        # The reference is a witness choice; the native optimization can choose all voltages.
        adjacent={n:[] for n in N}
        for outage in d['metadata']['scenario_outages'].values():
            if outage['type']=='line':
                e=outage['equipment'];a=d['connections']['line_origin'][e];b=d['connections']['line_destination'][e]
                adjacent[a].append(b);adjacent[b].append(a)
        signs={}
        for n in N:
            if n in signs:continue
            signs[n]=rng.choice((-1,1));stack=[n]
            while stack:
                a=stack.pop()
                for b in adjacent[a]:
                    if b not in signs:signs[b]=-signs[a];stack.append(b)
        voltage={n:1+signs[n]*rng.uniform(.010,.022) for n in N}
    if max(voltage.values())-min(voltage.values()) < .008:
        raise ValueError('Degenerate randomly chosen voltage reference; do not silently flatten it')
    W,dispatch,iterations = {},{},{}
    for t in ['0']+K:
        theta,lam,it = active_flow_newton(d,t,voltage,semantics)
        z = {'v':dict(voltage),'theta':theta,'p':{g:d['droop'][g]*lam if g in d['online']['generators'][t] else 0.0 for g in G},
             'q':{g:0.0 for g in G},'b':{n:0.0 for n in N}}
        recompute(d,t,z,semantics)
        remaining = {n:-z['sigma_Q'][n] for n in N}
        for g in d['online']['generators'][t]:
            n = d['connections']['generator_bus'][g]
            z['q'][g] = remaining[n]
            remaining[n] = 0.0
        z['b'] = {n:remaining[n]/voltage[n]**2 for n in N}
        recompute(d,t,z,semantics)
        if t != '0':
            z['delta'] = (lam-dispatch['0'])/semantics['droop_sign']
            z['rho_plus'] = {g:0.0 for g in d['online']['generators'][t]}
            z['rho_minus'] = dict(z['rho_plus'])
            z['nu_plus'] = {d['connections']['generator_bus'][g]:0.0 for g in d['online']['generators'][t]}
            z['nu_minus'] = dict(z['nu_plus'])
        W[t],dispatch[t],iterations[t] = z,lam,it
    return W,iterations


def quality_check(d,W):
    errors,stats = [],{}
    demand = sum(x['active'] for x in d['loads'].values())
    for t,z in W.items():
        pres,qres = sum(map(abs,z['sigma_P'].values())),sum(map(abs,z['sigma_Q'].values()))
        spread = max(z['v'].values())-min(z['v'].values())
        active_lines = sum(max(math.hypot(*z['flow'][e][:2]),math.hypot(*z['flow'][e][2:]))>.005*demand for e in d['online']['lines'][t])
        if pres > 1e-7 or qres > 1e-7: errors.append(t+': power balance slack cannot manufacture witness feasibility')
        if spread < .008: errors.append(t+': insufficient voltage variation')
        if active_lines < math.ceil(.5*len(d['online']['lines'][t])): errors.append(t+': insufficient nontrivial online flows')
        stats[t] = {'absolute_active_imbalance':pres,'absolute_reactive_imbalance':qres,'voltage_spread':spread,'nontrivial_lines':active_lines}
    for k in d['sets']['K']:
        lost_g = set(d['sets']['G'])-set(d['online']['generators'][k])
        lost_e = set(d['sets']['E'])-set(d['online']['lines'][k])
        impact = sum(abs(W['0']['p'][g]) for g in lost_g)+sum(max(math.hypot(*W['0']['flow'][e][:2]),math.hypot(*W['0']['flow'][e][2:])) for e in lost_e)
        if impact < .01*demand: errors.append(k+': outage was nearly inactive in the base state')
        stats[k]['outage_base_impact'] = impact
    if errors: raise ValueError('Quality rejection, no primitive mutation: '+'; '.join(errors))
    return stats


def calibrate(d,W,semantics):
    rng = random.Random(d['metadata']['seed']+98317)
    N,G,E,K = (d['sets'][x] for x in ('N','G','E','K'))
    T = ['0']+K
    utilization = {'generation':{},'line_rating':{}}
    for g in G:
        pp,qq = [W[t]['p'][g] for t in T if g in d['online']['generators'][t]],[W[t]['q'][g] for t in T if g in d['online']['generators'][t]]
        fraction = rng.uniform(.80,.92)
        width = max(max(qq)-min(qq),.01)
        qlo,qhi = min(qq)-.08*width,max(qq)+.08*width
        if semantics['generator_bounds_domain'] == 'all_generators' and any(g not in d['online']['generators'][t] for t in T):
            qlo,qhi = min(0,qlo),max(0,qhi)
        d['limits']['generation'][g] = {'active_lower':min(0,min(pp)),'active_upper':max(pp)/fraction,'reactive_lower':qlo,'reactive_upper':qhi}
        utilization['generation'][g] = fraction
    for n in N:
        values = [W[t]['b'][n] for t in T]
        margin = .08*max(max(values)-min(values),.005)
        d['limits']['shunt'][n] = {'lower':min(values)-margin,'upper':max(values)+margin}
    online={t:set(d['online']['lines'][t]) for t in T}
    for e in E:
        a,b = d['connections']['line_origin'][e],d['connections']['line_destination'][e]
        currents = {t:max(math.hypot(*W[t]['flow'][e][:2])/W[t]['v'][a],math.hypot(*W[t]['flow'][e][2:])/W[t]['v'][b]) for t in T if e in online[t]}
        if currents['0'] <= 1e-9: raise ValueError('Cannot calibrate a zero-load line with a loose arbitrary floor')
        normal = currents['0']/rng.uniform(.82,.95)
        peak = max((v for t,v in currents.items() if t!='0'),default=0)
        emergency = max(normal,peak/rng.uniform(.82,.95))
        d['limits']['line_rating'][e] = {'normal':normal,'emergency':emergency}
        utilization['line_rating'][e] = {'base':currents['0']/normal,'emergency_peak':peak/emergency,'emergency_nested_at_normal':emergency==normal}
    for t in T: recompute(d,t,W[t],semantics,True)
    if any(sum(sum(pair) for pair in z['overload'].values()) > 1e-9 for z in W.values()):
        raise ValueError('Witness overload is nonzero after calibration')
    return utilization


def make_instance(base,resolution):
    d = copy.deepcopy(base)
    semantics = resolution['semantics']
    frozen = d['metadata']['frozen_primitive_sha256']
    if digest(frozen_payload(d)) != frozen: raise ValueError('Frozen base changed')
    attempts = []
    for attempt in range(24):
        try:
            W,iterations = construct_witness(d,semantics,attempt)
            preliminary = validate(d,W,semantics,calibrating=True)
            if not preliminary['passed']: raise ValueError('Raw all-scenario polar witness infeasible: '+str(preliminary['violations'][:3]))
            quality = quality_check(d,W)
            attempts.append({'attempt':attempt+1,'accepted':True})
            break
        except ValueError as exc:
            attempts.append({'attempt':attempt+1,'accepted':False,'reason':str(exc)})
            if digest(frozen_payload(d)) != frozen: raise ValueError('Witness search mutated frozen data')
    else:
        raise ValueError('No quality witness after 24 voltage-decision candidates on unchanged primitives: '+str(attempts))
    utilization = calibrate(d,W,semantics)
    checked = validate(d,W,semantics)
    if not checked['passed']: raise ValueError('Calibrated original-row witness failed: '+str(checked['violations'][:3]))
    if digest(frozen_payload(d)) != frozen: raise ValueError('Calibration changed primitives')

    d["metadata"]["generation_stage"]="checked_original_rows"
    return d


def generate(seed,scale="large"):
    # Preserve the identifier of the original model contract.
    resolution = {
        "semantics": {'objective': 'base_plus_mean_all_contingencies',
                      'terminal_voltage': 'endpoint_bus',
                      'include_eq7': True,
                      'active_self_power': 2,
                      'flow_domain': 'online_lines',
                      'generator_bounds_domain': 'online_generators',
                      'droop_sign': 1,
                      'delta_meaning': 'frequency_drop_relative_to_base'},
        "contract_sha256": "802b31b190f60557970139c241d8d26396db2624eb694cf2af9b5c7aa340d656",
    }
    return make_instance(freeze_base(scale,1,seed,resolution),resolution),{}


PROBLEM = "P0438"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
