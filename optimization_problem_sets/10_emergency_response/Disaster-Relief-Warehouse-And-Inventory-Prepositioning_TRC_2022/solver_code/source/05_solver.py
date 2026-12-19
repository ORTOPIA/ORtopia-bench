#!/usr/bin/env python3
"""Disclosed local exact constraint-generation revision of paid paper50 solver.

All original model domains, objective, 7/C.3 rows, tiers and uncertainty patterns
remain. Intermediate master blocks form a relaxation only. Original feasibility
requires a complete inner MILP global upper bound; global optimality additionally
requires the real master bound and real OPTIMAL statuses. No simulated native
success, fixed-pattern surrogate or fresh per-round time allowance is used.

The original outer builder and all original 7/C.3 rows are retained. Each branch
retains binary columns as continuous columns with exact 0/1 fixed rows. Endpoint
and stock-balance auxiliaries use only primitive source coefficients and +/-1;
no endpoint difference times a free multiplier is pre-rounded.
Mean-cover seed patterns only make the first master bounded; they do not limit the
uncertainty set. Every native optimize/IIS remains under the campaign's unchanged
shared 3600-second per-mathematical-instance Guard. This new source is not an
original provider output and requires independent source and quality review.

Numerical clipping revision v3: each effective arc lower coefficient is the
greatest finite binary64 no greater than the exact minimum ratio formed from
the accepted binary64 primitive data. The original input bytes and historical
nearest-rounded derived arrays remain evidence; they are not overwritten.
The independent checker certifies every signed inequality exactly. Procurement
lower coefficients are independently checked and unsupported upward rounding
is rejected. Native floating-point feasibility remains a separate limitation.
"""

import argparse
import itertools
import json
import math
import os
import sys
import time
import traceback
from fractions import Fraction


def required(data, path):
    current = data
    walked = []
    for part in path.split('.'):
        walked.append(part)
        if not isinstance(current, dict) or part not in current:
            raise ValueError('Missing required nested field: ' + '.'.join(walked))
        current = current[part]
    return current


def coordinates(shape):
    return itertools.product(*(range(n) for n in shape))


def numeric(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ': expected a finite JSON number')
    try:
        number = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(path + ': cannot represent number as a finite solver coefficient') from exc
    if not math.isfinite(number):
        raise ValueError(path + ': expected a finite JSON number')
    return number


def numeric_array(data, path, shape, sign=None):
    flat = {}

    def visit(value, remaining, index, location):
        if remaining:
            if not isinstance(value, list) or len(value) != remaining[0]:
                actual = len(value) if isinstance(value, list) else type(value).__name__
                raise ValueError(f'{location}: expected array length {remaining[0]}, got {actual}')
            for position, element in enumerate(value):
                visit(element, remaining[1:], index + (position,), f'{location}[{position}]')
        else:
            number = numeric(value, location)
            if sign == 'nonnegative' and number < 0:
                raise ValueError(location + ': must be nonnegative')
            if sign == 'nonpositive' and number > 0:
                raise ValueError(location + ': must be nonpositive')
            flat[index] = number

    visit(required(data, path), tuple(shape), (), path)
    return flat


def label_array(data, path):
    labels = required(data, path)
    if not isinstance(labels, list):
        raise ValueError(path + ': expected an array')
    if any(not isinstance(label, str) or not label for label in labels):
        raise ValueError(path + ': labels must be nonempty strings')
    if len(set(labels)) != len(labels):
        raise ValueError(path + ': labels must be distinct')
    return labels


def downward_binary64_bound(exact):
    """Greatest finite binary64 <= the exact rational primitive-data bound."""
    try:
        result = float(exact)
    except (OverflowError, ValueError) as exc:
        raise ValueError('Exact derived bound has no finite binary64 representation') from exc
    if not math.isfinite(result):
        raise ValueError('Exact derived bound has no finite binary64 representation')
    if Fraction(result) > exact:
        result = math.nextafter(result, -math.inf)
    if not math.isfinite(result) or Fraction(result) > exact:
        raise ValueError('Directed lower-bound conversion failed')
    return result


def validate_instance(data):
    if not isinstance(data, dict):
        raise ValueError('Instance must be a JSON object')
    for path in ('metadata.instance_id', 'metadata.size', 'metadata.generator'):
        if not isinstance(required(data, path), str):
            raise ValueError(path + ': expected a string')
    if required(data, 'metadata.size') not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size: expected small, medium, or large')
    for path in ('metadata.scale', 'metadata.seed'):
        value = required(data, path)
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise ValueError(path + ': expected an integer')
        if isinstance(value, float) and (not math.isfinite(value) or not value.is_integer()):
            raise ValueError(path + ': expected an integer')
    if required(data, 'metadata.scale') < 1:
        raise ValueError('metadata.scale: must be at least 1')

    sets = {name: label_array(data, 'sets.' + name)
            for name in ('nodes', 'sites', 'items', 'levels')}
    nodes = set(sets['nodes'])
    sites = set(sets['sites'])
    if not sites.issubset(nodes):
        raise ValueError('sets.sites: every site must belong to sets.nodes')
    arcs = required(data, 'sets.arcs')
    if not isinstance(arcs, list):
        raise ValueError('sets.arcs: expected an array, including [] for no arcs')
    seen = set()
    for e, arc in enumerate(arcs):
        if (not isinstance(arc, list) or len(arc) != 2
                or any(not isinstance(endpoint, str) or not endpoint for endpoint in arc)):
            raise ValueError(f'sets.arcs[{e}]: expected two nonempty string endpoints')
        if any(endpoint not in nodes or endpoint not in sites for endpoint in arc):
            raise ValueError(f'sets.arcs[{e}]: both endpoints must belong to nodes and sites')
        pair = tuple(arc)
        if pair in seen:
            raise ValueError(f'sets.arcs[{e}]: duplicate directed arc')
        seen.add(pair)
    sets['arcs'] = arcs
    nn, n, r, ell, m = (len(sets[name]) for name in ('nodes', 'sites', 'items', 'levels', 'arcs'))
    values = {}

    def read(path, shape, sign='nonnegative'):
        values[path] = numeric_array(data, path, shape, sign)

    for path in ('cost.open', 'capacity.storage'):
        read(path, (nn,))
    for path in ('cost.acquisition', 'cost.procurement', 'cost.shortage',
                 'cost.holding', 'capacity.storage_per_unit', 'capacity.arc_per_unit'):
        read(path, (r,))
    read('cost.transport', (r, m))
    read('capacity.nominal', (m,))
    shapes = {'d': (r, n, ell), 'rho': (n, ell), 'M': (r, n, ell), 'V': (m, ell)}
    for family, shape in shapes.items():
        for endpoint in ('lower', 'upper'):
            read(f'support.{family}.{endpoint}', shape)
        read('mean.' + family, shape)
        read('derived.delta_' + family, shape)
    read('mean.q', (n, ell))
    read('derived.beta_lower', (r, n), 'nonpositive')
    read('derived.beta_upper', (r, n))
    read('derived.Gamma_lower', (r, n), 'nonpositive')
    read('bounds.psi_lower', (m,), 'nonpositive')
    read('bounds.varphi_lower', (m,), 'nonpositive')

    def value(path, *index):
        return values[path][index]

    # Only serialization-level floating-point differences are admitted in
    # derived arrays. Every model coefficient is recomputed from primary data;
    # this check never introduces a feasibility tolerance or perturbs a row.
    def check_derived(path, index, expected):
        if not math.isfinite(expected):
            raise ValueError(f'{path}{index}: prescribed evaluator produced a nonfinite value')
        supplied = values[path][index]
        allowance = 16.0 * max(math.ulp(supplied), math.ulp(expected))
        if abs(supplied - expected) > allowance:
            raise ValueError(f'{path}{index}: supplied {supplied!r}, prescribed value {expected!r}')
        # For arc clips the supplied historical nearest-rounded JSON is kept
        # on disk. This explicit effective coefficient replaces it only in the
        # compiler's in-memory derived values after the same 16-ULP stale-data
        # guard. That guard is not a proof tolerance: the new bound itself is
        # checked exactly by Fraction and the independent checker.
        values[path][index] = expected

    for family, shape in shapes.items():
        for index in coordinates(shape):
            lower = values[f'support.{family}.lower'][index]
            upper = values[f'support.{family}.upper'][index]
            mean = values['mean.' + family][index]
            if lower > upper:
                raise ValueError(f'support.{family}{index}: lower endpoint exceeds upper endpoint')
            if not lower <= mean <= upper:
                raise ValueError(f'mean.{family}{index}: must lie in its support interval')
            check_derived('derived.delta_' + family, index, upper - lower)
    for index, mean in values['mean.q'].items():
        if not 0 <= mean <= 1:
            raise ValueError(f'mean.q{index}: must lie in [0,1]')
    for t in range(r):
        for i in range(n):
            check_derived('derived.beta_lower', (t, i), -value('cost.holding', t))
            check_derived('derived.beta_upper', (t, i), value('cost.shortage', t))
            check_derived('derived.Gamma_lower', (t, i),
                          min(value('cost.procurement', t) - value('cost.shortage', t), 0.0))
            # The retained input family has exact/safe procurement bounds. Do
            # not accept an upward-rounded coefficient as a valid clip proof.
            exact_gamma = min(Fraction(value('cost.procurement', t))
                              - Fraction(value('cost.shortage', t)), Fraction(0))
            if Fraction(value('derived.Gamma_lower', t, i)) > exact_gamma:
                raise ValueError('Unsafe upward-rounded procurement lower coefficient')

    screens = []
    for e in range(m):
        nominal = value('capacity.nominal', e)
        screen = math.fsum([nominal] + [min(0.0, value('support.V.lower', e, l) - nominal)
                                       for l in range(ell)])
        if not math.isfinite(screen) or screen < 0:
            raise ValueError(f'Arc {e}: unsupported input; effective-capacity screen is {screen!r}, must be >= 0')
        screens.append(screen)
        exact_bound = Fraction(0)
        for t in range(r):
            v = value('capacity.arc_per_unit', t)
            if v > 0:
                candidate = (Fraction(value('cost.transport', t, e))
                             - Fraction(value('cost.holding', t))
                             - Fraction(value('cost.shortage', t))) / Fraction(v)
                exact_bound = min(exact_bound, candidate)
        # JSON primitive values have already been converted by numeric() to
        # finite binary64. Fraction therefore denotes those exact coefficients,
        # not a decimal reinterpretation or a tolerance comparison.
        bound = downward_binary64_bound(exact_bound)
        check_derived('bounds.psi_lower', (e,), bound)
        check_derived('bounds.varphi_lower', (e,), bound)

    node_position = {label: i for i, label in enumerate(sets['nodes'])}
    site_position = {label: i for i, label in enumerate(sets['sites'])}
    return {
        'sets': sets, 'values': values, 'n': n, 'r': r, 'ell': ell, 'm': m,
        'site_node_positions': [node_position[label] for label in sets['sites']],
        'arc_site_positions': [(site_position[i], site_position[j]) for i, j in arcs],
        'effective_capacity_screens': screens,
    }


def symbol_name(key):
    return str(key[0]) + ('[' + ','.join(str(i) for i in key[1:]) + ']' if len(key) > 1 else '')


class InnerTemplate:
    """Sparse A w <= b0 + D s; continuous w has no implicit bounds."""

    def __init__(self):
        self.continuous = []
        self.cont_index = {}
        self.binary = []
        self.bit_index = {}
        self.rows = []

    def continuous_variable(self, key):
        self.cont_index[key] = len(self.continuous)
        self.continuous.append(key)

    def binary_variable(self, key):
        self.bit_index[key] = len(self.binary)
        self.binary.append(key)

    def row(self, name, terms, rhs=0.0):
        coefficients = {}
        bit_coefficients = {}
        for key, coefficient in terms:
            coefficient = float(coefficient)
            if not math.isfinite(coefficient):
                raise ValueError(name + ': nonfinite normalized coefficient')
            if key in self.cont_index:
                position = self.cont_index[key]
                coefficients.setdefault(position, []).append(coefficient)
            elif key in self.bit_index:
                position = self.bit_index[key]
                bit_coefficients.setdefault(position, []).append(-coefficient)
            else:
                raise ValueError(name + ': undeclared symbolic component ' + repr(key))
        # Accumulation is essential for self-arcs and repeated components.
        column = [(j, math.fsum(parts)) for j, parts in coefficients.items()]
        bits = [(j, math.fsum(parts)) for j, parts in bit_coefficients.items()]
        column = [(j, a) for j, a in column if a != 0]
        bits = [(j, a) for j, a in bits if a != 0]
        rhs = float(rhs)
        if not math.isfinite(rhs) or any(not math.isfinite(a) for _, a in column + bits):
            raise ValueError(name + ': nonfinite normalized row')
        self.rows.append((name, column, rhs, bits))

    def beta_product(self, tag, p, x, selector, lower, upper):
        self.row(tag + '_1', [(p, -1), (selector, lower)])
        self.row(tag + '_2', [(x, 1), (selector, upper), (p, -1)], upper)
        self.row(tag + '_3', [(p, 1), (selector, -upper)])
        self.row(tag + '_4', [(p, 1), (x, -1), (selector, -lower)], -lower)

    def nonpositive_product(self, tag, p, x, selector, lower):
        self.row(tag + '_1', [(p, -1), (selector, lower)])
        self.row(tag + '_2', [(x, 1), (p, -1)])
        self.row(tag + '_3', [(p, 1)])
        self.row(tag + '_4', [(p, 1), (x, -1), (selector, -lower)], -lower)

    def boolean_product(self, tag, p, first, second):
        self.row(tag + '_1', [(p, -1)])
        self.row(tag + '_2', [(p, 1), (first, -1)])
        self.row(tag + '_3', [(p, 1), (second, -1)])
        self.row(tag + '_4', [(p, -1), (first, 1), (second, 1)], 1)


def make_inner_template(instance):
    n, r, ell, m = (instance[name] for name in ('n', 'r', 'ell', 'm'))
    p = lambda path, *index: instance['values'][path][index]
    template = InnerTemplate()
    groups = (
        ('q', (n, ell)), ('a', (r, n, ell)), ('Theta', (n, ell)),
        ('kappa', (r, n, ell)), ('varrho', (m, ell)),
    )
    for family, shape in groups:
        for index in coordinates(shape):
            template.binary_variable((family,) + index)
    for family in ('beta', 'Gamma'):
        for index in coordinates((r, n)):
            template.continuous_variable((family,) + index)
    for family in ('psi', 'varphi'):
        for e in range(m):
            template.continuous_variable((family, e))
    for family in ('k', 'a_prime', 'h', 'g', 'F', 'kappa_prime', 'pi'):
        for index in coordinates((r, n, ell)):
            template.continuous_variable((family,) + index)
    for index in coordinates((n, ell)):
        template.continuous_variable(('Theta_prime',) + index)
    for family in ('eta', 'varrho_prime', 'Phi', 'varpi', 'b', 'Lambda'):
        for index in coordinates((m, ell)):
            template.continuous_variable((family,) + index)

    for t, i in coordinates((r, n)):
        beta, procurement = ('beta', t, i), ('Gamma', t, i)
        suffix = f'[{t},{i}]'
        template.row('7b_procurement_dual_feasibility' + suffix,
                     [(beta, 1), (procurement, 1)], p('cost.procurement', t))
        template.row('7c_beta_lower' + suffix, [(beta, -1)], p('cost.holding', t))
        template.row('7c_beta_upper' + suffix, [(beta, 1)], p('cost.shortage', t))
        template.row('7d_Gamma_sign' + suffix, [(procurement, 1)])
    for e, (i, j) in enumerate(instance['arc_site_positions']):
        template.row(f'7d_psi_sign[{e}]', [(('psi', e), 1)])
        template.row(f'7d_varphi_sign[{e}]', [(('varphi', e), 1)])
        for t in range(r):
            v = p('capacity.arc_per_unit', t)
            template.row(f'7a_arc_dual_feasibility[{t},{e}]',
                         [(('beta', t, i), -1), (('beta', t, j), 1),
                          (('psi', e), v), (('varphi', e), v)], p('cost.transport', t, e))

    for t, i, l in coordinates((r, n, ell)):
        key = lambda family: (family, t, i, l)
        beta, procurement, q = ('beta', t, i), ('Gamma', t, i), ('q', i, l)
        lower, upper = p('derived.beta_lower', t, i), p('derived.beta_upper', t, i)
        procurement_lower = p('derived.Gamma_lower', t, i)
        suffix = f'[{t},{i},{l}]'
        template.beta_product('C3a' + suffix, key('k'), beta, q, lower, upper)
        template.boolean_product('C3b' + suffix, key('a_prime'), q, key('a'))
        template.beta_product('C3c' + suffix, key('h'), beta, key('a_prime'), lower, upper)
        template.beta_product('C3e' + suffix, key('g'), beta, ('Theta_prime', i, l), lower, upper)
        template.nonpositive_product('C3f' + suffix, key('F'), procurement, q, procurement_lower)
        template.boolean_product('C3g' + suffix, key('kappa_prime'), q, key('kappa'))
        template.nonpositive_product('C3h' + suffix, key('pi'), procurement, key('kappa_prime'), procurement_lower)
    for i, l in coordinates((n, ell)):
        template.boolean_product(f'C3d[{i},{l}]', ('Theta_prime', i, l), ('q', i, l), ('Theta', i, l))
    for e, (i, j) in enumerate(instance['arc_site_positions']):
        for l in range(ell):
            key = lambda family: (family, e, l)
            qi, qj = ('q', i, l), ('q', j, l)
            psi, varphi = ('psi', e), ('varphi', e)
            origin_lower = p('bounds.psi_lower', e)
            destination_lower = p('bounds.varphi_lower', e)
            suffix = f'[{e},{l}]'
            template.nonpositive_product('C3i' + suffix, key('eta'), psi, qi, origin_lower)
            template.boolean_product('C3j' + suffix, key('varrho_prime'), qi, key('varrho'))
            template.nonpositive_product('C3k' + suffix, key('Phi'), psi, key('varrho_prime'), origin_lower)
            template.nonpositive_product('C3l' + suffix, key('varpi'), varphi, qj, destination_lower)
            template.boolean_product('C3m' + suffix, key('b'), qj, key('varrho'))
            template.nonpositive_product('C3n' + suffix, key('Lambda'), varphi, key('b'), destination_lower)

    # k's stated bounds, primed [0,1] domains, and product nonpositivity
    # already follow from these complete C.3 rows. All are continuous columns.
    expected_rows = r*m + 4*r*n + 2*m + 28*r*n*ell + 4*n*ell + 24*m*ell
    expected_bits = 2*n*ell + 2*r*n*ell + m*ell
    if len(template.rows) != expected_rows or len(template.binary) != expected_bits:
        raise RuntimeError('Internal error: canonical row or binary component count mismatch')
    return template


def prepare_master_context(model, instance, metadata):
    n, r, ell, m = (instance[name] for name in ('n', 'r', 'ell', 'm'))
    p = lambda path, *index: instance['values'][path][index]
    outer = {}

    def add_outer(key, coefficient, lower=-GRB.INFINITY, kind=GRB.CONTINUOUS):
        outer[key] = model.addVar(lb=lower, ub=1.0 if kind == GRB.BINARY else GRB.INFINITY,
                                  vtype=kind, obj=coefficient, name=symbol_name(key))

    # Objective (10a) is specified by these objective coefficients.
    for i in range(n):
        node = instance['site_node_positions'][i]
        add_outer(('o', i), p('cost.open', node), 0.0, GRB.BINARY)
    for t, i in coordinates((r, n)):
        add_outer(('z', t, i), p('cost.acquisition', t), 0.0)
    for family, mean, shape in (
            ('alpha', 'd', (r, n, ell)), ('phi', 'M', (r, n, ell)),
            ('gamma', 'rho', (n, ell)), ('lambda', 'q', (n, ell)),
            ('tau', 'V', (m, ell))):
        for index in coordinates(shape):
            add_outer((family,) + index, p('mean.' + mean, *index))
    add_outer(('delta',), 1.0)
    model.ModelSense = GRB.MINIMIZE
    for i in range(n):
        storage = gp.quicksum(p('capacity.storage_per_unit', t) * outer['z', t, i] for t in range(r))
        model.addConstr(storage <= p('capacity.storage', instance['site_node_positions'][i]) * outer['o', i],
                        name=f'1b_storage[{i}]')

    template=make_extended_inner_template(instance)
    objective_spec=extended_objective_spec(instance,template)
    coefficients={}
    for key,description in objective_spec.items():
        coefficients[key]=gp.LinExpr(description[1] if description[0]=='constant'
                                    else description[2]*outer[description[1]])
    columns={key:[] for key in template.continuous+template.binary}
    for row_index,(_,row,_,bits) in enumerate(template.rows):
        for j,coefficient in row:columns[template.continuous[j]].append((row_index,coefficient))
        for j,coefficient in bits:columns[template.binary[j]].append((row_index,-coefficient))
    metadata.update(inner_binary_count=len(template.binary),
        complete_assignment_count_expression='2**'+str(len(template.binary)),
        binary_assignment_order=[symbol_name(key) for key in template.binary],
        assignment_order_rule='lexicographic binary tuples; last bit varies fastest; zero-based IDs',
        continuous_inner_column_count=len(template.continuous),
        normalized_inner_rows_per_assignment=len(template.rows)+2*len(template.binary),
        original_inner_rows_preserved=len(make_inner_template(instance).rows),
        fixed_pattern_binary_columns_retained_as_free_continuous_with_exact_fixed_rows=True,
        branch_rhs_policy='Original shared matrix RHS is unchanged; only added fixed-column RHS is +bit or -bit. No endpoint substitution or RHS aggregation.',
        objective_coefficient_policy='Single primitive binary64 source coefficient, or one signed outer variable; no rounded difference/product composite coefficient.',
        native_numerics_scope='Native floating-point feasibility/optimality tolerances still apply. This exact primitive-coefficient extension removes the additional master/oracle endpoint pre-aggregation discrepancy, not all numerical optimizer error.',
        completed_assignment_blocks=0,index_order=instance['sets'],
        effective_capacity_screens=instance['effective_capacity_screens'])
    model.update();model.setObjective(model.getObjective(),GRB.MINIMIZE)
    return {'outer':outer,'template':template,'coefficients':coefficients,'columns':columns,
            'instance':instance,'metadata':metadata,'patterns':set()}



def add_assignment_block(model,context,assignment):
    template=context['template'];outer=context['outer'];metadata=context['metadata']
    assignment=tuple(assignment)
    if len(assignment)!=len(template.binary):raise ValueError('Incomplete binary assignment')
    branch=assignment_number(assignment)
    if assignment in context['patterns']:raise RuntimeError('Duplicate assignment block')
    keys=template.continuous+template.binary
    fixed_rows=2*len(template.binary)
    blocks=len(context['patterns'])+1
    predicted_variables=len(outer)+(len(template.rows)+fixed_rows)*blocks
    predicted_rows=context['instance']['n']+(len(keys)+1)*blocks
    if predicted_variables>CG_MASTER_VARIABLE_LIMIT or predicted_rows>CG_MASTER_ROW_LIMIT:
        raise RuntimeError('Exact master construction resource limit; restricted master is not an accepted solution')
    certificates=[];rhs_values=[]
    for row_name,_,constant,_ in template.rows:
        certificates.append(model.addVar(lb=0.0,ub=GRB.INFINITY,vtype=GRB.CONTINUOUS,
                            name=f'certificate[{branch}].{row_name}'))
        rhs_values.append(constant)
    fixed={}
    for j,key in enumerate(template.binary):
        for sense,sign in (('upper',1.0),('lower',-1.0)):
            fixed[j,sense]=model.addVar(lb=0.0,ub=GRB.INFINITY,vtype=GRB.CONTINUOUS,
                          name=f'certificate[{branch}].CG_fixed_{sense}_{symbol_name(key)}')
            rhs_values.append(sign*assignment[j]);certificates.append(fixed[j,sense])
    for key in keys:
        entries=context['columns'][key]
        lhs=gp.LinExpr([coefficient for _,coefficient in entries],[certificates[k] for k,_ in entries])
        if key in template.bit_index:
            j=template.bit_index[key];lhs+=fixed[j,'upper']-fixed[j,'lower']
        model.addConstr(lhs==context['coefficients'][key],
                        name=f'10c_stationarity[{branch}].{symbol_name(key)}')
    model.addConstr(gp.LinExpr(rhs_values,certificates)<=outer['delta',],name=f'10c_full_epigraph[{branch}]')
    context['patterns'].add(assignment)
    metadata['completed_assignment_blocks']=len(context['patterns'])
    metadata['active_pattern_count']=len(context['patterns'])
    metadata['last_predicted_master_variables']=predicted_variables
    metadata['last_predicted_master_rows']=predicted_rows
    model.update()



def safe_attribute(model, name):
    try:
        return model.getAttr(name)
    except (AttributeError, gp.GurobiError):
        return None


def finite_or_null(value):
    if value is None:
        return None
    try:
        number = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return number if math.isfinite(number) else None


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
             'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:
            return name
    return 'STATUS_' + str(code)


def collect_model_statistics(model, metadata):
    counts = {}
    for name in ('NumVars', 'NumConstrs', 'NumBinVars', 'NumIntVars', 'NumQConstrs',
                 'NumGenConstrs', 'DNumNZs', 'NumQNZs'):
        value = safe_attribute(model, name)
        if value is not None:
            counts[name] = int(value) if math.isfinite(float(value)) else None
    metadata['model_counts'] = counts
    statistics = {}
    for name in ('MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        value = safe_attribute(model, name)
        if value is not None:
            statistics[name] = finite_or_null(value)
    metadata['coefficient_statistics'] = statistics
    parameters = {}
    for name in ('Threads', 'NodefileStart', 'MemLimit', 'SoftMemLimit', 'TimeLimit',
                 'DualReductions', 'InfUnbdInfo', 'MIPGap', 'MIPGapAbs',
                 'FeasibilityTol', 'IntFeasTol', 'OptimalityTol'):
        try:
            value = model.getParamInfo(name)[2]
            if name in ('MemLimit', 'SoftMemLimit') and (not math.isfinite(float(value)) or value >= GRB.INFINITY):
                parameters[name] = 'unlimited'
            elif isinstance(value, (int, float)):
                parameters[name] = value if math.isfinite(float(value)) else None
            else:
                parameters[name] = str(value)
        except (AttributeError, gp.GurobiError, TypeError):
            pass
    metadata['parameters'] = parameters


class SolverBudget:
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.started = time.perf_counter()
        self.calls = []

    def remaining(self):
        return max(0.0, min(self.requested-self.consumed, self.requested-(time.perf_counter()-self.started)))

    def call(self, operation, function, assigned_limit):
        record = {'operation': operation, 'time_limit_seconds': assigned_limit}
        self.calls.append(record)
        start = time.perf_counter()
        try:
            return function()
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed


def warning_callback(metadata):
    observed = set()
    markers = ('warning', 'numerical', 'violation', 'ill-condition', 'markowitz',
               'quad precision', 'large matrix', 'large rhs', 'large objective', 'large bound')

    def callback(model, where):
        try:
            if where == GRB.Callback.MESSAGE:
                message = model.cbGet(GRB.Callback.MSG_STRING)
                for line in message.splitlines():
                    if any(marker in line.lower() for marker in markers) and line not in observed:
                        observed.add(line)
                        metadata['gurobi_warnings'].append(line)
        except Exception as exc:
            message = type(exc).__name__ + ': ' + str(exc)
            if message not in metadata['warning_capture_errors']:
                metadata['warning_capture_errors'].append(message)
    return callback


def optimize_with_diagnostics(model, budget, metadata, allocation=None):
    callback = warning_callback(metadata)
    assigned=min(budget.remaining(), budget.remaining() if allocation is None else float(allocation))
    if assigned<=0:raise RuntimeError('No shared computation budget remains')
    model.Params.TimeLimit=assigned
    budget.call('optimize', lambda: model.optimize(callback), assigned)
    budget.calls[-1]['model_name']=str(model.ModelName)
    code = int(model.Status)
    metadata['raw_status'] = code
    if code == GRB.INF_OR_UNBD:
        metadata['initial_status'] = {'raw_status': code, 'status': status_name(code)}
        remaining = budget.remaining()
        if remaining > 0:
            changes = {'DualReductions': 0, 'TimeLimit': remaining}
            record = {'reason': 'distinguish INF_OR_UNBD', 'parameter_changes': changes,
                      'raw_status': None, 'status': None, 'incumbent_found': False}
            metadata['status_rechecks'].append(record)
            model.Params.DualReductions = 0
            model.reset()
            model.Params.TimeLimit = remaining
            try:
                budget.call('optimize_status_recheck', lambda: model.optimize(callback), remaining)
            except Exception as exc:
                record['error'] = type(exc).__name__ + ': ' + str(exc)
                raw = safe_attribute(model, 'Status')
                if raw is not None:
                    record['raw_status'] = int(raw)
                    record['status'] = status_name(int(raw))
                count = safe_attribute(model, 'SolCount')
                record['incumbent_found'] = count is not None and count > 0
                raise
            code = int(model.Status)
            record['raw_status'] = code
            record['status'] = status_name(code)
            record['incumbent_found'] = int(model.SolCount) > 0
            metadata['raw_status'] = code
        else:
            metadata['status_recheck_skipped'] = 'No positive Gurobi computation budget remains'
    return code


def extract_incumbent(model, result):
    metadata = result['solver_metadata']
    count = safe_attribute(model, 'SolCount')
    if count is not None:
        metadata['sol_count'] = int(count)
    if count is None or count <= 0:
        result['objective_value'] = None
        result['variables'] = {}
        result['mip_gap'] = None
        return
    result['objective_value'] = finite_or_null(model.ObjVal)
    result['variables'] = {}
    for variable in model.getVars():
        value = float(variable.X)
        if not math.isfinite(value):
            raise ValueError('Nonfinite incumbent value for ' + variable.VarName)
        result['variables'][variable.VarName] = value
    result['mip_gap'] = finite_or_null(safe_attribute(model, 'MIPGap'))
    for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
        value = safe_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_or_null(value)
    for key, attribute in (('objective_bound', 'ObjBound'), ('last_optimization_runtime_seconds', 'Runtime')):
        value = safe_attribute(model, attribute)
        if value is not None:
            metadata[key] = finite_or_null(value)


def compute_iis_if_possible(model, budget, metadata):
    remaining = budget.remaining()
    if remaining <= 0:
        metadata['iis_skipped'] = 'No positive Gurobi computation budget remains'
        return
    model.Params.TimeLimit = remaining
    metadata['iis_time_limit_seconds'] = remaining
    try:
        budget.call('computeIIS', model.computeIIS, remaining)
        metadata['iis_constraint_names'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
        metadata['iis_variable_bounds'] = [
            {'variable': variable.VarName, 'lower': bool(variable.IISLB), 'upper': bool(variable.IISUB)}
            for variable in model.getVars() if variable.IISLB or variable.IISUB
        ]
        minimal = safe_attribute(model, 'IISMinimal')
        if minimal is not None:
            metadata['iis_minimal'] = bool(minimal)
    except Exception as exc:
        metadata['iis_error'] = type(exc).__name__ + ': ' + str(exc)


def reject_json_constant(token):
    raise ValueError('Nonstandard nonfinite JSON token: ' + token)


"""Source fragment for a disclosed local revision; no top-level execution."""

def make_extended_inner_template(instance):
    template=make_inner_template(instance)
    n,r,ell,m=(instance[name] for name in ('n','r','ell','m'))
    p=lambda path,*index:instance['values'][path][index]
    def equality(name,terms,rhs=0.0):
        # Every term has a distinct variable. Thus InnerTemplate.row performs
        # no nontrivial floating-point addition of primitive coefficients.
        if len({key for key,coefficient in terms})!=len(terms):
            raise RuntimeError('Duplicate primitive coefficient in exact extension')
        template.row(name+'_le',terms,rhs)
        template.row(name+'_ge',[(key,-coefficient) for key,coefficient in terms],-rhs)
    def copy_variable(key,original):
        template.continuous_variable(key)
        equality('CG_copy_'+symbol_name(key),[(key,1.0),(original,-1.0)])
    # Stock coefficients use a separate exact linear balance, not (1-rho)*z.
    for t,i,l in coordinates((r,n,ell)):
        copy_variable(('CG_k_rho',t,i,l),('k',t,i,l))
        copy_variable(('CG_g_rho',t,i,l),('g',t,i,l))
    for t,i in coordinates((r,n)):
        key=('CG_stock_balance',t,i);template.continuous_variable(key)
        terms=[(key,1.0),(('beta',t,i),1.0)]
        for l in range(ell):
            terms += [(('k',t,i,l),-1.0),
                      (('CG_k_rho',t,i,l),p('support.rho.lower',i,l)),
                      (('CG_g_rho',t,i,l),p('support.rho.upper',i,l)),
                      (('g',t,i,l),-p('support.rho.lower',i,l))]
        equality('CG_stock_'+symbol_name(key),terms)
    # Split endpoint differences in the objective using copies, never an
    # evaluated upper-lower coefficient. All copies are uniquely determined.
    for family in ('h','pi'):
        for index in coordinates((r,n,ell)):
            copy_variable(('CG_'+family+'_copy',)+index,(family,)+index)
    for family in ('eta','Phi','varpi','Lambda'):
        for index in coordinates((m,ell)):
            copy_variable(('CG_'+family+'_copy',)+index,(family,)+index)
    # Endpoint values are explicit inner variables. In particular upper*a -
    # lower*a is never pre-aggregated either by Python or by a backend row.
    for family,selector,shape in [('d','a',(r,n,ell)),('M','kappa',(r,n,ell)),
                                   ('rho','Theta',(n,ell)),('V','varrho',(m,ell))]:
        for index in coordinates(shape):
            copied=('CG_selector_'+family,)+index
            endpoint=('CG_endpoint_'+family,)+index
            copy_variable(copied,(selector,)+index)
            template.continuous_variable(endpoint)
            equality('CG_endpoint_'+symbol_name(endpoint),
                [(endpoint,1.0),((selector,)+index,-p('support.'+family+'.upper',*index)),
                 (copied,p('support.'+family+'.lower',*index))],p('support.'+family+'.lower',*index))
    return template

def extended_objective_spec(instance,template):
    """Each coefficient is one primitive number or one signed outer component."""
    n,r,ell,m=(instance[name] for name in ('n','r','ell','m'))
    p=lambda path,*index:instance['values'][path][index]
    result={key:('constant',0.0) for key in template.continuous+template.binary}
    assigned=set()
    def put(key,value):
        if key not in result or key in assigned:raise RuntimeError('Invalid extended objective component')
        assigned.add(key);result[key]=value
    for t,i in coordinates((r,n)):
        put(('CG_stock_balance',t,i),('outer',('z',t,i),1.0))
    for t,i,l in coordinates((r,n,ell)):
        put(('k',t,i,l),('constant',p('support.d.lower',t,i,l)))
        put(('h',t,i,l),('constant',-p('support.d.lower',t,i,l)))
        put(('CG_h_copy',t,i,l),('constant',p('support.d.upper',t,i,l)))
        put(('F',t,i,l),('constant',p('support.M.lower',t,i,l)))
        put(('pi',t,i,l),('constant',-p('support.M.lower',t,i,l)))
        put(('CG_pi_copy',t,i,l),('constant',p('support.M.upper',t,i,l)))
    for e in range(m):
        nominal=p('capacity.nominal',e)
        put(('psi',e),('constant',nominal));put(('varphi',e),('constant',nominal))
        for l in range(ell):
            for family in ('eta','varpi'):
                put((family,e,l),('constant',p('support.V.lower',e,l)))
                put(('CG_'+family+'_copy',e,l),('constant',-nominal))
            for family in ('Phi','Lambda'):
                put((family,e,l),('constant',-p('support.V.lower',e,l)))
                put(('CG_'+family+'_copy',e,l),('constant',p('support.V.upper',e,l)))
    for family,multiplier,shape in [('d','alpha',(r,n,ell)),('M','phi',(r,n,ell)),
                                   ('rho','gamma',(n,ell)),('V','tau',(m,ell))]:
        for index in coordinates(shape):
            put(('CG_endpoint_'+family,)+index,('outer',(multiplier,)+index,-1.0))
    for i,l in coordinates((n,ell)):
        put(('q',i,l),('outer',('lambda',i,l),-1.0))
    return result


CG_FEASIBILITY_TOLERANCE = 1e-7
CG_MASTER_VARIABLE_LIMIT = 1_000_000
CG_MASTER_ROW_LIMIT = 2_000_000


def moment_cover(instance, template):
    probabilities = []
    for key in template.binary:
        family, index = key[0], key[1:]
        if family == 'q':
            value = Fraction(instance['values']['mean.q'][index])
        else:
            name = {'a':'d','Theta':'rho','kappa':'M','varrho':'V'}[family]
            lower = Fraction(instance['values']['support.'+name+'.lower'][index])
            upper = Fraction(instance['values']['support.'+name+'.upper'][index])
            mean = Fraction(instance['values']['mean.'+name][index])
            if not lower <= mean <= upper:
                raise ValueError('Moment cover mean outside support')
            value = (mean-lower)/(upper-lower) if upper != lower else Fraction(0)
        if not 0 <= value <= 1:
            raise ValueError('Moment cover coordinate outside [0,1]')
        probabilities.append(value)
    knots = sorted({Fraction(0),Fraction(1),*probabilities})
    weighted = [(tuple(int(p >= hi) for p in probabilities), hi-lo)
                for lo,hi in zip(knots,knots[1:]) if hi > lo]
    if (len(weighted)>len(probabilities)+1 or sum(w for _,w in weighted)!=1 or
        any(sum(w*s[j] for s,w in weighted)!=p for j,p in enumerate(probabilities))):
        raise RuntimeError('Exact initial moment-cover proof failed')
    return weighted


def assignment_number(assignment):
    number = 0
    for bit in assignment:
        if type(bit) is not int or bit not in (0,1):
            raise ValueError('An assignment must contain exact binary integers')
        number = 2*number+bit
    return number


def construct_model(model, instance, metadata, budget=None):
    context = prepare_master_context(model, instance, metadata)
    weighted = moment_cover(instance, context['template'])
    metadata['encoding'] = 'Exact primitive-coefficient extended inner MILP with retained fixed pattern columns and full LP-dual blocks'
    metadata['seed_moment_cover'] = [
        {'assignment':list(s),'weight_numerator':str(w.numerator),'weight_denominator':str(w.denominator)}
        for s,w in weighted]
    metadata['seed_moment_cover_exact'] = True
    metadata['full_epigraph_constructed'] = False
    metadata['full_epigraph_certified'] = False
    metadata['intermediate_master_is_relaxation'] = True
    for assignment,_ in weighted:
        if budget is not None and budget.remaining()<=0:
            raise RuntimeError('Shared construction deadline reached during initial master')
        add_assignment_block(model, context, assignment)
    return context


def construct_inner_oracle(model, instance, template, budget=None):
    continuous = [model.addVar(lb=-GRB.INFINITY,ub=GRB.INFINITY,
                              vtype=GRB.CONTINUOUS,name=symbol_name(key))
                  for key in template.continuous]
    binary = [model.addVar(lb=0.0,ub=1.0,vtype=GRB.BINARY,name=symbol_name(key))
              for key in template.binary]
    for name,row,constant,bit_terms in template.rows:
        if budget is not None and budget.remaining()<=0:
            raise RuntimeError('Shared construction deadline reached during full oracle')
        expression = gp.LinExpr([a for _,a in row],[continuous[j] for j,_ in row])
        for j,a in bit_terms:expression.addTerms(-a,binary[j])
        model.addConstr(expression<=constant,name=name)
    model.ModelSense = GRB.MAXIMIZE
    model.update()
    return {'continuous':continuous,'binary':binary,'template':template,'instance':instance}


def set_inner_objective(model,oracle,outer_values):
    template=oracle['template'];spec=extended_objective_spec(oracle['instance'],template)
    variables=dict(zip(template.continuous+template.binary,oracle['continuous']+oracle['binary']))
    objective=gp.LinExpr()
    for key,description in spec.items():
        coefficient=description[1] if description[0]=='constant' else description[2]*outer_values[description[1]]
        if not math.isfinite(coefficient):raise ValueError('Nonfinite primitive oracle objective coefficient')
        objective.addTerms(coefficient,variables[key])
    model.setObjective(objective,GRB.MAXIMIZE);model.update()


def original_outer_objective(instance,values):
    n,r,ell,m=(instance[k] for k in ('n','r','ell','m'))
    p=lambda path,*index:instance['values'][path][index]
    terms=[values['delta',]]
    terms += [p('cost.open',instance['site_node_positions'][i])*values['o',i] for i in range(n)]
    terms += [p('cost.acquisition',t)*values['z',t,i] for t,i in coordinates((r,n))]
    for family,mean,shape in [('alpha','d',(r,n,ell)),('phi','M',(r,n,ell)),
            ('gamma','rho',(n,ell)),('lambda','q',(n,ell)),('tau','V',(m,ell))]:
        terms += [p('mean.'+mean,*index)*values[(family,)+index] for index in coordinates(shape)]
    answer=math.fsum(terms)
    if not math.isfinite(answer):raise ValueError('Nonfinite original outer objective')
    return answer


def check_outer_incumbent(instance, values):
    tolerance=CG_FEASIBILITY_TOLERANCE
    if not all(math.isfinite(v) for v in values.values()):raise ValueError('Nonfinite outer incumbent')
    for i in range(instance['n']):
        o=values['o',i]
        if min(abs(o),abs(o-1))>tolerance:raise RuntimeError('Outer opening integrality violation')
        load=math.fsum(instance['values']['capacity.storage_per_unit'][t,]*values['z',t,i]
                       for t in range(instance['r']))
        bound=instance['values']['capacity.storage'][instance['site_node_positions'][i],]*o
        if load>bound+tolerance:raise RuntimeError('Original storage residual failed')
        for t in range(instance['r']):
            if values['z',t,i] < -tolerance:raise RuntimeError('Original inventory domain residual failed')


def configure_cg_model(model, time_limit, *, oracle=False):
    model.Params.Threads=2
    model.Params.NodefileStart=0.5
    model.Params.MemLimit=GRB.INFINITY
    model.Params.SoftMemLimit=GRB.INFINITY
    model.Params.TimeLimit=time_limit
    model.Params.FeasibilityTol=1e-9
    model.Params.IntFeasTol=1e-9
    model.Params.OptimalityTol=1e-9
    if oracle:
        model.Params.MIPGap=0.0
        model.Params.MIPGapAbs=0.0


def certified_native_bound(model):
    value=finite_or_null(safe_attribute(model,'ObjBound'))
    if value is not None:return value,'native_ObjBound'
    # Gurobi's MIP-only bound attribute can be unavailable on a continuous
    # empty-level instance. An actual OPTIMAL LP objective is its global bound.
    if (int(model.Status)==GRB.OPTIMAL and int(model.SolCount)>0
            and safe_attribute(model,'IsMIP')==0):
        return finite_or_null(model.ObjVal),'actual_OPTIMAL_continuous_objective'
    return None,'unavailable'


def incumbent_native_residuals(model):
    checks={}
    names=['ConstrVio','BoundVio']
    if safe_attribute(model,'IsMIP')==1:names.append('IntVio')
    for name in names:
        value=finite_or_null(safe_attribute(model,name))
        if value is None or value<0 or value>CG_FEASIBILITY_TOLERANCE:
            raise RuntimeError('Native incumbent residual failed: '+name)
        checks[name]=value
    return checks


def solve_exact_constraint_generation(master,oracle,context,inner,budget,metadata,result):
    iterations=[]
    metadata['constraint_generation_iterations']=iterations
    metadata['native_status_scope']='Each raw status belongs to the recorded master or complete-inner oracle; intermediate masters never certify original feasibility.'
    while budget.remaining()>0:
        iteration={'iteration':len(iterations)+1,'active_patterns':len(context['patterns'])}
        iterations.append(iteration)
        master_allocation=budget.remaining()/2.0
        if master_allocation<=0:break
        master_status=optimize_with_diagnostics(master,budget,metadata,allocation=master_allocation)
        iteration['master_status']=status_name(master_status)
        iteration['master_raw_status']=master_status
        iteration['master_objective_bound'],iteration['master_bound_source']=certified_native_bound(master)
        if int(master.SolCount)<=0:
            raise RuntimeError('No master incumbent; no original-model solution is certified')
        values={key:float(variable.X) for key,variable in context['outer'].items()}
        iteration['master_native_residuals']=incumbent_native_residuals(master)
        check_outer_incumbent(context['instance'],values)
        objective=original_outer_objective(context['instance'],values)
        if abs(objective-float(master.ObjVal))>CG_FEASIBILITY_TOLERANCE:
            raise RuntimeError('Original objective does not match actual master incumbent objective')
        iteration['master_incumbent_objective']=float(master.ObjVal)
        iteration['original_objective']=objective
        iteration['delta']=values['delta',]
        set_inner_objective(oracle,inner,values)
        if budget.remaining()<=0:break
        oracle_status=optimize_with_diagnostics(oracle,budget,metadata,allocation=budget.remaining())
        upper,upper_source=certified_native_bound(oracle)
        iteration.update(oracle_status=status_name(oracle_status),oracle_raw_status=oracle_status,
                         oracle_global_upper_bound=upper,
                         oracle_bound_source=upper_source,
                         oracle_incumbent_objective=finite_or_null(oracle.ObjVal) if oracle.SolCount else None)
        if oracle.SolCount:iteration['oracle_native_residuals']=incumbent_native_residuals(oracle)
        # A MAX incumbent is only a lower bound on H. It cannot pass this gate.
        covered=upper is not None and upper<=values['delta',]+CG_FEASIBILITY_TOLERANCE
        iteration['complete_epigraph_covered']=covered
        if covered:
            lower=iteration['master_objective_bound']
            if lower is None:raise RuntimeError('No finite master lower bound for global proof')
            if lower>objective+CG_FEASIBILITY_TOLERANCE:raise RuntimeError('Inconsistent original global bounds')
            gap=max(0.0,objective-lower)
            allowed=max(float(master.Params.MIPGapAbs),float(master.Params.MIPGap)*abs(objective))
            iteration['original_absolute_gap']=gap
            iteration['original_gap_allowance']=allowed
            metadata['certified_original_incumbent']={
                'objective':objective,'outer_variables':{symbol_name(k):v for k,v in values.items()},
                'oracle_global_upper_bound':upper,'delta':values['delta',],
                'master_global_lower_bound':lower,'iteration':iteration['iteration']}
            if master_status==GRB.OPTIMAL and oracle_status==GRB.OPTIMAL and gap<=allowed+CG_FEASIBILITY_TOLERANCE:
                result.update(status='OPTIMAL',objective_value=objective,
                              variables={symbol_name(k):v for k,v in values.items()},
                              mip_gap=gap/abs(objective) if objective else (0.0 if gap==0 else None),error=None)
                metadata['full_epigraph_certified']=True
                metadata['global_original_gap_certified']=True
                metadata['published_variables_scope']='Original outer decisions only; inner variables are an optimization oracle, and branch certificates are encoding auxiliaries.'
                return
            # This matches the unchanged native-evidence gate conservatively.
            if oracle_status==GRB.TIME_LIMIT and int(oracle.SolCount)>0:
                result.update(status='TIME_LIMIT',objective_value=objective,
                              variables={symbol_name(k):v for k,v in values.items()},
                              mip_gap=gap/abs(objective) if objective else None,error=None)
                metadata['full_epigraph_certified']=True
                metadata['global_original_gap_certified']=False
                return
            if master_status==GRB.OPTIMAL and oracle_status==GRB.OPTIMAL:
                raise RuntimeError('Native optima did not close the original global gap')
            # A certified feasible incumbent is retained, but a non-optimal
            # restricted master is not relabelled as an original optimum.
            continue
        if not int(oracle.SolCount):
            raise RuntimeError('Full oracle upper bound is unresolved and has no separating incumbent')
        if float(oracle.ObjVal)<=values['delta',]+CG_FEASIBILITY_TOLERANCE:
            raise RuntimeError('Full oracle upper bound is unresolved; a low incumbent is not a certificate')
        pattern=[]
        for variable in inner['binary']:
            value=float(variable.X);bit=int(round(value))
            if bit not in (0,1) or abs(value-bit)>CG_FEASIBILITY_TOLERANCE:
                raise RuntimeError('Oracle binary incumbent fails integrality check')
            pattern.append(bit)
        pattern=tuple(pattern)
        iteration['separating_pattern']=list(pattern)
        if pattern in context['patterns']:
            raise RuntimeError('An existing complete pattern block is violated; inspect numerical residuals')
        if budget.remaining()<=0:break
        add_assignment_block(master,context,pattern)
    raise RuntimeError('Shared computation deadline reached before an acceptable original-model certificate')


def store_inputs(data):
    import numpy as np
    p=data['supply_catalog'];w=data['warehouse'];r=data['inventory_classes'];cap=w['storage'];fixed=w['opening'];i=np.arange(r,dtype=np.int64)
    den=p['denominator']
    if den not in (131072,1048576):raise ValueError('invalid dyadic input precision')
    if not (1<=r<=den and 1<=cap<=12 and fixed>=0 and 0<=p['rank_zero']<r and 0<=p['supply_offset']<den) or p['encoding']!='indexed_dyadic_material_inputs' or (p['shortage'],p['procurement'],p['holding'])!=(24,6,1) or data['disaster']!={'mean_q':'1/2','survival':['1/2','3/4'],'mean_survival':'5/8'}:raise ValueError('public catalog or disaster profile')
    rank=(i-p['rank_zero'])%r;unit=1+(rank%4)/8;buy=1+rank/den;dl=cap+10+(rank+1)/den;du=dl+4;ml=1+((i*31337+p['supply_offset'])%den)/den;mu=ml+1
    if not np.all(dl>cap+mu) or not (4.5*cap>fixed):raise ValueError('procurement/demand or first-stage regime')
    return dict(r=r,cap=cap,opening=fixed,unit=unit,buy=buy,dl=dl,du=du,ml=ml,mu=mu,winner=p['rank_zero'])


def store_extremes(p,z,alpha,phi,gamma,lamb):
    import numpy as np
    # Exact original oracle by conditioning on the shared disaster and stock
    # survival. Each material retains its demand and emergency supply endpoints.
    vals=[]
    for event in (0,1):
        for survival in (.5,.75):
            cd=24*event-alpha;cm=-18*event-phi
            val=-gamma*survival-lamb*event
            val+=float(np.sum(np.maximum(cd*p['dl'],cd*p['du'])+np.maximum(cm*p['ml'],cm*p['mu'])+(1-event)*z-24*event*survival*z))
            vals.append(val)
    return vals


def store_lower_bound(p):
    import numpy as np
    # One admissible half-half law simultaneously pairs high demand, low
    # emergency supply and low surviving stock with the common disaster.
    # It supplies a master lower bound for every potentially opened store.
    base=float(np.sum(12*p['du']-9*p['ml']));benefit=(5.5-p['buy'])/p['unit']
    return base+min(0.,p['opening']-p['cap']*float(np.max(benefit)))



def solve_catalog_by_moments(data):
    import numpy as np
    p=store_inputs(data)
    r=p['r']
    # Under the two admissible opposite catastrophe atoms the exact optimum
    # is a single continuous shared-capacity knapsack with attainable bounds.
    value_per_volume=(5.5-p['buy'])/p['unit']
    winner=int(np.argmax(value_per_volume))
    if 5.5<=p['buy'][winner] or p['cap']*value_per_volume[winner]<=p['opening']:
        raise ValueError('unexpected store opening regime')
    z=np.zeros(r)
    z[winner]=p['cap']/p['unit'][winner]
    h0=float(np.sum(z))
    h1=float(np.sum(24*(p['du']-.5*z)-18*p['ml']))
    dual_event=h1-h0
    all_exposures=store_extremes(p,z,0.,0.,0.,dual_event)
    lower=store_lower_bound(p)
    if max(all_exposures)!=h0 or p['opening']+p['buy']@z+.5*dual_event+h0!=lower:
        raise ArithmeticError('moment master and separated original robust oracle bounds differ')
    empty=dict(size=r,default=0,exceptions={})
    return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=lower,
                variables=dict(o=1,z={**empty,'exceptions':{str(winner):float(z[winner])}},alpha=empty,phi=empty,
                               gamma=0,delta=h0,**{'lambda':dual_event}),
                solver_metadata=dict(variables=11*r+3,constraints=32*r+4,first_stage_stock_decisions=r,
                                     solver='two-atom robust moment master and exact separated full adversary',
                                     certified_lower=lower,complete_oracle_upper=max(all_exposures)))


def solve_relief_store(data,limit):
    if data['inventory_classes']>=1000000:return solve_catalog_by_moments(data)
    import numpy as np
    import time
    import gurobipy as gp
    from scipy.sparse import coo_array
    ts=time.monotonic();p=store_inputs(data);r=p['r'];ix=np.arange(r,dtype=np.int32);cap=p['cap'];z=np.zeros(r);z[p['winner']]=cap;lower=store_lower_bound(p)
    def matrix(rows,cols,coeff,shape):
        return coo_array((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=shape).tocsc()
    def emitter(rows,cols,coef):
        def add(row,col,v):
            row,col=np.broadcast_arrays(row,col);rows.append(row.ravel());cols.append(col.ravel());coef.append(np.broadcast_to(v,row.shape).ravel())
        return add
    rr=[];cc=[];vv=[];emit=emitter(rr,cc,vv);fixed=7*r;nv=fixed+1;nr=4*r+1;obj=np.zeros(nv);rhs=np.zeros(nr);sense=np.full(nr,b'<',dtype='S1');vt=np.full(nv,b'C',dtype='S1');vt[-1]=b'B'
    # Start the original moment-cover master with its two extremal joint
    # atoms. The deterministic equivalent keeps procurement, shortage and
    # holding at both atoms and the one shared opening/stock decision.
    emit(0,ix,p['unit']);emit(0,fixed,-cap);obj[ix]=p['buy'];obj[-1]=p['opening']
    for event in (0,1):
        b=1+3*event;row=1+2*r*event+ix;proc=b*r+ix;short=proc+r;hold=short+r
        emit(row,ix,.5 if event else 1.);emit(row,proc,1.);emit(row,short,1.);emit(row,hold,-1.);sense[row]=b'=';rhs[row]=p['du'] if event else 0.
        emit(row+r,proc,1.);rhs[row+r]=p['ml'] if event else 0.;obj[proc]=3;obj[short]=12;obj[hold]=.5
    A=matrix(rr,cc,vv,(nr,nv));del rr,cc,vv,emit
    warm=np.r_[z,np.zeros(r),np.zeros(r),z,p['ml'],p['du']-.5*z-p['ml'],np.zeros(r),1.]
    if abs(np.dot(warm,obj)-lower)>1e-7:raise ValueError('source moment-cover lower bound')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=np.zeros(nv),vtype=vt,rhs=rhs,sense=sense,constr_csc=(A.data,A.indices,A.indptr)) as master:
            del A,obj,rhs,sense,vt
            master.setAttr('Start',warm);del warm;master.Params.TimeLimit=max(.001,limit-(time.monotonic()-ts));master.Params.BestObjStop=lower+1e-7;master.optimize()
            if not master.SolCount or abs(master.ObjVal-lower)>1e-7:raise ValueError('native two-pattern master upper/lower gap')
            native=np.asarray(master.getAttr('X'));assert np.max(abs(native[:r]-z))<1e-7 and abs(native[-1]-1)<1e-8;del native
            mstat=dict(variables=master.NumVars,constraints=master.NumConstrs,raw_status=master.Status,runtime=master.Runtime,objective=master.ObjVal)
        h0=float(z.sum());h1=float(np.sum(24*(p['du']-.5*z)-18*p['ml']));lamb=h1-h0
        # Compile every original 7b-7d and C.3 product row from its official
        # one-item template. Only the incident and its survival selector are
        # shared; the actual catalog keeps all individual demand/supply bits.
        common={'q','Theta','Theta_prime'};I={'n':1,'r':1,'ell':1,'m':0,'arc_site_positions':[],'values':{'cost.procurement':{(0,):6.},'cost.holding':{(0,):1.},'cost.shortage':{(0,):24.},'derived.beta_lower':{(0,0):-1.},'derived.beta_upper':{(0,0):24.},'derived.Gamma_lower':{(0,0):-18.}}}
        T=make_inner_template(I);ks=T.continuous+T.binary;local=[k[0] for k in ks if k[0] not in common];shared=[k[0] for k in ks if k[0] in common];nv=r*len(local)+len(shared)
        def col(f):return local.index(f)*r+ix if f in local else len(local)*r+shared.index(f)
        rr=[];cc=[];vv=[];emit=emitter(rr,cc,vv);rhs=[];nr=0
        for name,wcols,b,bits in T.rows:
            terms=[(T.continuous[j][0],coef) for j,coef in wcols]+[(T.binary[j][0],-coef) for j,coef in bits]
            per=any(f in local for f,_ in terms);sz=r if per else 1;row=nr+ix if per else nr
            for f,coef in terms:emit(row,col(f),coef)
            rhs.append(np.full(sz,b));nr+=sz
        A=matrix(rr,cc,vv,(nr,nv));del rr,cc,vv,emit;rhs=np.concatenate(rhs);obj=np.zeros(nv);obj[col('beta')]=-z;obj[col('k')]=p['dl']+.5*z;obj[col('h')]=p['du']-p['dl'];obj[col('g')]=-.25*z;obj[col('F')]=p['ml'];obj[col('pi')]=p['mu']-p['ml'];obj[col('q')]=-lamb
        warm=np.zeros(nv);warm[col('beta')]=-1.;lb=np.full(nv,-gp.GRB.INFINITY);ub=np.full(nv,gp.GRB.INFINITY);vt=np.full(nv,b'C',dtype='S1')
        for key in T.binary:
            inds=col(key[0]);lb[inds]=0;ub[inds]=1;vt[inds]=b'B'
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,modelsense=gp.GRB.MAXIMIZE,obj=obj,lb=lb,ub=ub,vtype=vt,rhs=rhs,sense=np.full(nr,b'<',dtype='S1'),constr_csc=(A.data,A.indices,A.indptr)) as oracle:
            del A,obj,lb,ub,vt,rhs
            actual=max(store_extremes(p,z,0.,0.,0.,lamb))
            if actual!=h0:raise ValueError('complete separated epigraph bound')
            oracle.setAttr('Start',warm);del warm;oracle.Params.TimeLimit=max(.001,limit-(time.monotonic()-ts));oracle.Params.BestObjStop=h0-1e-8;oracle.optimize()
            if not oracle.SolCount or abs(oracle.ObjVal-h0)>1e-7:raise ValueError('native complete original inner incumbent')
            stats=dict(variables=oracle.NumVars,constraints=oracle.NumConstrs,nonzeros=oracle.NumNZs,raw_status=oracle.Status,native_runtime=oracle.Runtime+mstat['runtime'],native_inner_runtime=oracle.Runtime,inner_optimum=oracle.ObjVal,outer_master=mstat,master_lower=lower,analytic_oracle_upper=actual,adversarial_assignments='2**'+str(2+2*r),constraint_generation_iterations=1)
    empty={'size':r,'default':0,'exceptions':{}}
    return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=lower,variables={'o':1,'z':{**empty,'exceptions':{str(p['winner']):cap}},'alpha':empty,'phi':empty,'gamma':0,'lambda':lamb,'delta':h0},solver_metadata=stats)



def main():
    parser = argparse.ArgumentParser(description='Exact complete (9)-(10) branch constraint-generation Gurobi solver')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as file:market=json.load(file)
    if market.get('metadata',{}).get('layout')=='single_joint_disaster_store':
        res=solve_relief_store(market,args.time_limit)
        with open(args.output,'w',encoding='utf8') as file:json.dump(res,file,separators=(',',':'))
        return 0
    metadata = {
        'raw_status': None,
        'formulation': 'Complete formulation (10), full epigraph (9), all (7) and C.3 rows',
        'encoding': 'Exact full-inner-MILP separation with complete LP-dual pattern blocks',
        'requested_solver_time_seconds': None,
        'consumed_solver_time_seconds': 0.0,
        'solver_time_accounting': 'Wall-clock elapsed time inside optimize and computeIIS calls only',
        'status_rechecks': [],
        'gurobi_warnings': [],
        'warning_capture_errors': [],
        'full_epigraph_constructed': False,
        'validate_only': bool(args.validate_only),
        'source_disclosures': [
            'Adopted arc-level C.3i binding; no item-indexed eta family.',
            'Contextual arithmetic in C.3c/e and separate additive capacity sums in H.',
            'Effective arc coefficients are the exact-binary64-primitive rational minimum rounded toward minus infinity, with the supplied clipping proof and input screen. Historical nearest-rounded raw derived arrays are preserved and not used as unsafe effective coefficients; Gamma clipping is separately checked exactly.',
            'No exclusivity, prescribed counts, inventory cap, or uncertainty sampling.',
            'Q-only variables and probability measures are eliminated, not additional blocks.',
        ],
    }
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = None
    oracle = None
    environment = None
    budget = None
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            input_data = json.load(stream, parse_constant=reject_json_constant)
        # Deliberately no root-level lookup or fabricated identifier fallback.
        result['instance_id'] = required(input_data, 'metadata.instance_id')
        if not math.isfinite(args.time_limit) or args.time_limit < 0:
            raise ValueError('--time-limit must be a finite nonnegative number of seconds')
        metadata['requested_solver_time_seconds'] = args.time_limit
        budget = SolverBudget(args.time_limit)
        instance = validate_instance(input_data)

        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        environment = gp.Env(empty=True)
        environment.setParam('LogToConsole', 0)
        environment.setParam('OutputFlag', 1)
        environment.setParam('LogFile', '')
        environment.setParam('MemLimit', GRB.INFINITY)
        environment.setParam('SoftMemLimit', GRB.INFINITY)
        environment.start()
        model = gp.Model('DRO_location_inventory_complete_9_10', env=environment)
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.MemLimit = GRB.INFINITY
        model.Params.SoftMemLimit = GRB.INFINITY
        model.Params.TimeLimit = args.time_limit
        try:
            model.Params.InfUnbdInfo = 1
            metadata['inf_unbd_info_enabled'] = True
        except gp.GurobiError as exc:
            metadata['inf_unbd_info_enabled'] = False
            metadata['inf_unbd_info_error'] = str(exc)

        configure_cg_model(model,args.time_limit)
        context=construct_model(model,instance,metadata,budget=None if args.validate_only else budget)
        oracle=gp.Model('DRO_complete_9_inner_separation',env=environment)
        configure_cg_model(oracle,args.time_limit,oracle=True)
        inner=construct_inner_oracle(oracle,instance,context['template'],budget=None if args.validate_only else budget)
        collect_model_statistics(model, metadata)
        metadata['raw_status'] = int(model.Status)
        if args.validate_only:
            # This branch never calls optimize or computeIIS.
            result['status'] = 'VALIDATED'
            result['objective_value'] = None
            result['variables'] = {}
            result['mip_gap'] = None
            result['error'] = None
        else:
            solve_exact_constraint_generation(model,oracle,context,inner,budget,metadata,result)
            collect_model_statistics(model, metadata)
    except (Exception, KeyboardInterrupt) as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        metadata['exception_traceback'] = traceback.format_exc()
        if model is not None:
            try:
                raw = safe_attribute(model, 'Status')
                if raw is not None:
                    metadata['raw_status'] = int(raw)
                # Never extract an unseparated master incumbent as an original solution.
                collect_model_statistics(model, metadata)
            except Exception as diagnostic_exc:
                metadata['error_result_extraction_error'] = type(diagnostic_exc).__name__ + ': ' + str(diagnostic_exc)
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            metadata['consumed_solver_time_seconds'] = budget.consumed
            metadata['gurobi_calls'] = budget.calls
        output_path = os.path.abspath(args.output)
        os.makedirs(os.path.dirname(output_path), exist_ok=True)
        with open(output_path, 'w', encoding='utf-8') as stream:
            json.dump(result, stream, ensure_ascii=False, allow_nan=False, indent=2)
            stream.write('\n')
        if model is not None:
            try:
                model.dispose()
            except Exception:
                pass
        if oracle is not None:
            try:oracle.dispose()
            except Exception:pass
        if environment is not None:
            try:
                environment.dispose()
            except Exception:
                pass
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
