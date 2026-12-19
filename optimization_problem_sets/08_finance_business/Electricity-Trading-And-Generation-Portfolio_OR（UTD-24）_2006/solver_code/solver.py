#!/usr/bin/env python3

"""solver.py: exact single-scenario MILP (1)-(24), using gurobipy.



Usage:

  python solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS

  python solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS --validate-only



The worker is supervised by a wall-clock watchdog. No alternative optimizer,

relaxation, artificial bound, exclusivity constraint, or feasibility repair is used.

"""

import argparse

import json

import math

import multiprocessing as mp

import os

import sys

import tempfile

import time

import traceback



# Every coded constraint is checked; the accompanying review maps the complete TeX.

from pathlib import Path as _ValidationPath

import importlib.util as _validation_import

_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))

_validation=_validation_import.module_from_spec(_validation_spec)

_validation_spec.loader.exec_module(_validation)







class BudgetExceeded(RuntimeError):

    pass





class Budget:

    def __init__(self, start, seconds):

        self.start = start

        self.deadline = start + seconds

        self.reserve = min(3.0, max(0.05, seconds * 0.12))

        self.work_deadline = self.deadline - self.reserve



    def remaining(self):

        return max(0.0, self.work_deadline - time.monotonic())



    def check(self):

        if self.remaining() <= 0:

            raise BudgetExceeded('Total execution budget exhausted before the current operation completed.')





def atomic_json(path, result):

    directory = os.path.dirname(os.path.abspath(path))

    fd, temporary = tempfile.mkstemp(prefix='.solver_', suffix='.json', dir=directory)

    try:

        with os.fdopen(fd, 'w', encoding='utf-8') as stream:

            json.dump(result, stream, ensure_ascii=True, allow_nan=False, separators=(',', ':'))

            stream.write('\n')

        os.replace(temporary, path)

    finally:

        if os.path.exists(temporary):

            os.unlink(temporary)





def base_result():

    return {

        'instance_id': None,

        'status': 'ERROR',

        'objective_value': None,

        'variables': {},

        'runtime_seconds': None,

        'mip_gap': None,

        'solver_metadata': {

            'raw_status': None,

            'status_rechecks': [],

            'diagnostics_skipped_due_to_budget': [],

            'diagnostic_errors': [],

            'numerical_warnings': [],

            'formulation': 'Single-scenario integrated affine-substituted MILP (1)-(24)',

            'formulation_selection': 'Experimental use of this precise formulation is not established; selected the complete final directly solvable supplied formulation.',

            'objective_sense': 'maximize',

            'model_changes_for_diagnostics': False

        },

        'error': 'Execution has not completed.'

    }





def nested(data, path):

    value = data

    prefix = []

    for key in path.split('.'):

        prefix.append(key)

        if not isinstance(value, dict):

            raise ValueError('Expected an object while reading ' + '.'.join(prefix))

        if key not in value:

            raise ValueError('Missing required field: ' + '.'.join(prefix))

        value = value[key]

    return value





def validate(data, budget):

    if not isinstance(data, dict):

        raise ValueError('The instance root must be a JSON object.')

    fields = (

        'T J sets.I sets.Gas sets.Coal sets.Nuc sets.days '

        'mappings.peak_status mappings.day_period mappings.day_segments '

        'H P alpha D PS PP PG PT ML CP NP q Q L l fuel.a fuel.b '

        'W varpi initial.YL initial.YS initial.YG initial.U '

        'bounds.FP_plus bounds.FP_minus bounds.YP_plus bounds.YP_minus'

    ).split()

    c = {field: nested(data, field) for field in fields}



    def integer(x, path):

        budget.check()

        if type(x) is not int:

            raise ValueError(path + ' must be an integer, not a boolean or floating-point value.')



    def number(x, path):

        budget.check()

        if type(x) not in (int, float):

            raise ValueError(path + ' must be a finite real JSON number, not a boolean.')

        try:

            finite = math.isfinite(x)

        except (OverflowError, ValueError):

            finite = False

        if not finite:

            raise ValueError(path + ' must be finite and representable as a solver numeric coefficient.')



    def nonnegative(x, path):

        number(x, path)

        if x < 0:

            raise ValueError(path + ' must be nonnegative.')



    def binary(x, path):

        integer(x, path)

        if x not in (0, 1):

            raise ValueError(path + ' must be the integer 0 or 1.')



    def array(x, n, path):

        budget.check()

        if not isinstance(x, list) or len(x) != n:

            raise ValueError(path + ' must be an array of length ' + str(n) + '.')



    def vector(x, n, path, leaf=number):

        array(x, n, path)

        for k, entry in enumerate(x):

            leaf(entry, '{}[{}]'.format(path, k))



    def identifiers(x, path):

        budget.check()

        if not isinstance(x, list):

            raise ValueError(path + ' must be an array.')

        if any(not isinstance(v, str) or not v for v in x):

            raise ValueError(path + ' must contain nonempty string identifiers.')

        if len(set(x)) != len(x):

            raise ValueError(path + ' must not contain duplicate identifiers.')



    def exact_object(x, keys, path):

        if not isinstance(x, dict) or set(x) != set(keys):

            raise ValueError(path + ' must have exactly these keys: ' + repr(sorted(keys)))



    # Metadata are optional diagnostics, not part of equations (1)-(24).



    integer(c['T'], 'T')

    if c['T'] < 1:

        raise ValueError('T must be at least 1.')

    T = c['T']

    vector(c['J'], T, 'J', integer)

    if any(j < 1 for j in c['J']):

        raise ValueError('Every J entry must be at least 1; evenness is not required.')

    J = c['J']

    for key in ('I', 'Gas', 'Coal', 'Nuc', 'days'):

        identifiers(c['sets.' + key], 'sets.' + key)

    I = c['sets.I']

    n = len(I)

    fuel_union = set()

    for key in ('Gas', 'Coal', 'Nuc'):

        members = set(c['sets.' + key])

        if not members.issubset(set(I)):

            raise ValueError('sets.' + key + ' must be a subset of sets.I.')

        fuel_union.update(members)

    for key in ('fuel.a', 'fuel.b'):

        exact_object(c[key], fuel_union, key)

        for identifier, value in c[key].items():

            number(value, key + '[' + repr(identifier) + ']')



    array(c['mappings.peak_status'], max(J), 'mappings.peak_status')

    if any(p not in ('on', 'off') for p in c['mappings.peak_status']):

        raise ValueError('mappings.peak_status entries must be exactly on or off.')

    days = c['sets.days']

    for key in ('mappings.day_period', 'mappings.day_segments'):

        exact_object(c[key], days, key)

    for d in days:

        t = c['mappings.day_period'][d]

        integer(t, 'mappings.day_period[' + repr(d) + ']')

        if not 1 <= t <= T:

            raise ValueError('Day ' + repr(d) + ' has a period outside 1,...,T.')

        seg = c['mappings.day_segments'][d]

        vector(seg, 2, 'mappings.day_segments[' + repr(d) + ']', integer)

        if seg[0] == seg[1] or any(not 1 <= j <= J[t - 1] for j in seg):

            raise ValueError('Day ' + repr(d) + ' must contain two distinct valid segment indices.')



    vector(c['H'], 2, 'H')

    if c['H'] != [16, 8]:

        raise ValueError('H must equal the source-fixed [16,8].')

    for key in ('P', 'alpha', 'ML'):

        number(c[key], key)

    for key in ('PT', 'CP', 'NP'):

        vector(c[key], T, key)

    for key in ('q', 'Q'):

        vector(c[key], n, key)

    for key in ('L', 'l'):

        vector(c[key], n, key, integer)



    def ragged(x, path, leaf=number):

        array(x, T, path)

        for t in range(T):

            vector(x[t], J[t], '{}[{}]'.format(path, t), leaf)



    for key in ('D', 'PS'):

        ragged(c[key], key)

    for key in ('W', 'varpi'):

        array(c[key], n, key)

        for i in range(n):

            ragged(c[key][i], '{}[{}]'.format(key, i), binary)

    for key in ('initial.YL', 'initial.YS'):

        array(c[key], T, key)

        for t in range(T):

            vector(c[key][t], 2, '{}[{}]'.format(key, t), nonnegative)

    vector(c['initial.YG'], T, 'initial.YG', nonnegative)

    array(c['initial.U'], n, 'initial.U')

    for i in range(n):

        vector(c['initial.U'][i], T, 'initial.U[{}]'.format(i), binary)



    for key in ('PP', 'PG', 'bounds.FP_plus', 'bounds.FP_minus', 'bounds.YP_plus', 'bounds.YP_minus'):

        array(c[key], T, key)

        leaf = nonnegative if key.startswith('bounds.') else number

        for s in range(T):

            array(c[key][s], T - s, '{}[{}]'.format(key, s))

            for offset in range(T - s):

                path = '{}[{}][{}]'.format(key, s, offset)

                if key == 'PG':

                    number(c[key][s][offset], path)

                else:

                    vector(c[key][s][offset], 2, path, leaf)

    N = 14 * (T * (T + 1) // 2) + 3 * T + (6 + 2 * n) * sum(J)

    size = 'small' if N <= 1000 else ('medium' if N <= 10000 else 'large')

    c['_N'] = N

    c['_size'] = size

    return c





def build_model(gp, c, budget, env):

    GRB = gp.GRB

    m = gp.Model('integrated_trading_generation_1_24', env=env)

    m.Params.Threads = 2

    V = {}

    expected_bounds = []

    T, J, I = c['T'], c['J'], c['sets.I']

    periods = range(1, T + 1)

    peaks = ('on', 'off')

    ep = {'on': 0, 'off': 1}

    A = [(s, t) for s in periods for t in range(s, T + 1)]

    AE = [(s, t, e) for s, t in A for e in peaks]

    TJ = [(t, j) for t in periods for j in range(1, J[t - 1] + 1)]

    TE = [(t, e) for t in periods for e in peaks]

    ITJ = [(i, t, j) for i in range(1, len(I) + 1) for t, j in TJ]



    def tri(field, s, t, e=None):

        value = c[field][s - 1][t - s]

        return value if e is None else value[ep[e]]



    def family(name, keys, lb=-GRB.INFINITY, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, bounds=None):

        variables = {}

        for key in keys:

            budget.check()

            upper = tri(bounds, *key) if bounds is not None else ub

            variable = m.addVar(lb=lb, ub=upper, vtype=vtype,

                                name=name + '[' + ','.join(map(str, key)) + ']')

            variables[key] = variable

            if bounds is not None:

                expected_bounds.append((variable, upper, bounds, key))

        V[name] = variables



    for name in ('FP', 'YP'):

        family(name, AE)

    for name in ('FP_plus', 'FP_minus', 'YP_plus', 'YP_minus'):

        family(name, AE, lb=0.0, bounds='bounds.' + name)

    for name in ('FG', 'YG'):

        family(name, A, lb=0.0)

    family('ZP', TE)

    family('ZG', [(t,) for t in periods])

    for name in ('SP', 'TG', 'SG', 'SC', 'SN', 'C'):

        family(name, TJ)

    family('G', ITJ)

    family('U', ITJ, lb=0.0, ub=1.0, vtype=GRB.BINARY)



    def add(expression, name, *index):

        budget.check()

        m.addConstr(expression, name=name + '[' + ','.join(map(str, index)) + ']')



    def previous(component, s, t, e):

        if s == 1:

            field = 'initial.YL' if component == 'YP_plus' else 'initial.YS'

            return c[field][t - 1][ep[e]]

        return V[component][s - 1, t, e]



    for s, t, e in AE:

        k = (s, t, e)

        add(V['FP'][k] == V['FP_plus'][k] - V['FP_minus'][k], 'electricity_trade_decomposition_1', *k)

        add(V['YP'][k] == V['YP_plus'][k] - V['YP_minus'][k], 'electricity_holding_decomposition_2', *k)

        add(V['YP_plus'][k] == previous('YP_plus', s, t, e) + V['FP_plus'][k], 'long_electricity_holding_accumulation_3', *k)

        add(V['YP_minus'][k] == previous('YP_minus', s, t, e) + V['FP_minus'][k], 'short_electricity_holding_accumulation_4', *k)

        gas_previous = c['initial.YG'][t - 1] if s == 1 else V['YG'][s - 1, t]

        # Equation (5) deliberately has one identical equality per peak status.

        add(V['YG'][s, t] == gas_previous + V['FG'][s, t], 'gas_holding_accumulation_5', *k)



    for s in periods:

        for e in peaks:

            for trade, holding, name in (

                ('FP_plus', 'YP_plus', 'long_electricity_liquidity_limit_6'),

                ('FP_minus', 'YP_minus', 'short_electricity_liquidity_limit_7')

            ):

                add(gp.quicksum(V[trade][s, t, e] for t in range(s, T + 1)) <=

                    c['alpha'] * gp.quicksum(previous(holding, s, t, e) for t in range(s, T + 1)), name, s, e)



    for t, e in TE:

        add(V['ZP'][t, e] == (J[t - 1] / 2.0) * gp.quicksum(

            tri('PP', s, t, e) * c['H'][ep[e]] * V['FP'][s, t, e]

            for s in range(1, t + 1)), 'electricity_forward_cost_8', t, e)

    for t in periods:

        add(V['ZG'][t,] == gp.quicksum(tri('PG', s, t) * V['FG'][s, t]

            for s in range(1, t + 1)), 'gas_forward_cost_9', t)



    margin = {}

    for t, j in TJ:

        e = c['mappings.peak_status'][j - 1]

        margin[t, j] = ((c['D'][t - 1][j - 1] * c['P'] -

                         V['SP'][t, j] * c['PS'][t - 1][j - 1]) * c['H'][ep[e]] - V['C'][t, j])

    profits = {}

    for t in periods:

        profits[t] = gp.quicksum(margin[t, j] for j in range(1, J[t - 1] + 1)) - gp.quicksum(V['ZP'][t, e] for e in peaks)

        add(profits[t] >= c['PT'][t - 1], 'period_profit_threshold_10', t)

        add(V['YG'][t, t] == gp.quicksum(V['SG'][t, j] for j in range(1, J[t - 1] + 1)), 'gas_balance_12', t)



    generator_position = {identifier: i + 1 for i, identifier in enumerate(I)}

    fuel_specs = (

        ('Gas', 'SG', 'affine_gas_consumption_13'),

        ('Coal', 'SC', 'affine_coal_consumption_14'),

        ('Nuc', 'SN', 'affine_nuclear_consumption_15')

    )

    for t, j in TJ:

        e = c['mappings.peak_status'][j - 1]

        add(V['YP'][t, t, e] + V['SP'][t, j] + V['TG'][t, j] == c['D'][t - 1][j - 1], 'electricity_balance_11', t, j)

        for fuel_set, variable, name in fuel_specs:

            identifiers = c['sets.' + fuel_set]

            # Intercepts are fixed constants, including when U=0.

            add(V[variable][t, j] == gp.quicksum(c['fuel.a'][identifier] +

                c['fuel.b'][identifier] * V['G'][generator_position[identifier], t, j]

                for identifier in identifiers), name, t, j)

        add(V['C'][t, j] == V['ZG'][t,] / J[t - 1] + c['NP'][t - 1] * V['SN'][t, j] +

            c['CP'][t - 1] * V['SC'][t, j], 'generation_cost_16', t, j)

        add(V['TG'][t, j] == gp.quicksum(V['G'][i, t, j] for i in range(1, len(I) + 1)), 'total_generation_17', t, j)



    for i, t, j in ITJ:

        u, g = V['U'][i, t, j], V['G'][i, t, j]

        old_u = c['initial.U'][i - 1][t - 1] if j == 1 else V['U'][i, t, j - 1]

        add(c['q'][i - 1] * u <= g, 'operating_generation_lower_bound_18', i, t, j)

        add(g <= c['Q'][i - 1] * u, 'operating_generation_upper_bound_18', i, t, j)

        for k in range(j + 1, min(j + c['L'][i - 1] - 1, J[t - 1]) + 1):

            add(u - old_u <= V['U'][i, t, k], 'minimum_up_time_19', i, t, j, k)

        for k in range(j + 1, min(j + c['l'][i - 1] - 1, J[t - 1]) + 1):

            add(old_u - u <= 1 - V['U'][i, t, k], 'minimum_down_time_20', i, t, j, k)

        add(u <= c['W'][i - 1][t - 1][j - 1], 'scheduled_availability_21', i, t, j)

        add(u <= c['varpi'][i - 1][t - 1][j - 1], 'forced_availability_22', i, t, j)



    for day_position, d in enumerate(c['sets.days'], 1):

        t = c['mappings.day_period'][d]

        add(gp.quicksum(margin[t, j] for j in c['mappings.day_segments'][d]) -

            (2.0 / J[t - 1]) * gp.quicksum(V['ZP'][t, e] for e in peaks) + c['ML'] >= 0,

            'daily_loss_limit_23', day_position)

    m.setObjective(gp.quicksum(profits[t] for t in periods), GRB.MAXIMIZE)

    m.update()

    if m.NumVars != c['_N']:

        raise RuntimeError('Declared variable count mismatch: built {}, expected {}.'.format(m.NumVars, c['_N']))

    # Fail rather than silently accepting a finite input bound as native infinity.

    for variable, supplied, field, index in expected_bounds:

        if variable.UB != float(supplied):

            raise ValueError('Gurobi did not preserve the finite bound {}{} = {!r}; exact native representation is unavailable.'.format(field, index, supplied))

    budget.check()

    return m, V





def status_name(GRB, code):

    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',

             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',

             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',

             'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')

    for name in names:

        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:

            return name

    return 'STATUS_' + str(code)





def finite_or_none(value):

    value = float(value)

    return value if math.isfinite(value) else None





def worker(instance_path, stage_path, start, seconds, validate_only):

    result = base_result()

    md = result['solver_metadata']

    md['requested_time_limit_seconds'] = seconds

    budget = Budget(start, seconds)

    model = None

    env = None

    phase = 'input_loading'



    def save():

        md['phase'] = phase

        result['runtime_seconds'] = time.monotonic() - start

        atomic_json(stage_path, result)



    def skip(name):

        if name not in md['diagnostics_skipped_due_to_budget']:

            md['diagnostics_skipped_due_to_budget'].append(name)



    def optional_attr(attribute, target, key):

        try:

            value = model.getAttr(attribute)

            if isinstance(value, float):

                value = finite_or_none(value)

            target[key] = value

        except (AttributeError, gp.GurobiError) as exc:

            md['diagnostic_errors'].append({'operation': 'getAttr(' + attribute + ')', 'error': str(exc)})



    try:

        with open(instance_path, 'r', encoding='utf-8') as stream:

            data = json.load(stream)

        if not isinstance(data, dict):

            raise ValueError('The instance root must be a JSON object.')

        result['instance_id'] = data.get('metadata', {}).get('instance_id')

        result['error'] = 'Execution incomplete: input validation has not finished.'

        save()

        phase = 'validation'

        c = validate(data, budget)

        md['declared_scalar_variable_count'] = c['_N']

        md['scale_band'] = c['_size']

        md['generator_order'] = c['sets.I']

        md['day_order'] = c['sets.days']

        md['peak_order'] = ['on', 'off']

        md['variable_encoding'] = 'Each family is a list of {index, value}; mathematical indices are one-based and G/U generator indices are identifiers.'

        budget.check()

        # Direct gurobipy use; an import/license failure is an ERROR, never a fallback.

        import gurobipy as gp

        md['gurobi_version'] = list(gp.gurobi.version())

        phase = 'model_construction'

        env = gp.Env(empty=True)

        env.setParam('OutputFlag', 1)

        env.setParam('LogToConsole', 0)

        env.start()

        budget.check()

        model, V = build_model(gp, c, budget, env)

        md['raw_status'] = int(model.Status)

        md['num_variables'] = int(model.NumVars)

        md['num_constraints'] = int(model.NumConstrs)

        md['num_binary_variables'] = int(model.NumBinVars)

        md['num_nonzeros'] = int(model.NumNZs)

        model.Params.TimeLimit = 3600

        try:

            model.Params.InfUnbdInfo = 1

            md['inf_unbd_info_enabled'] = True

        except gp.GurobiError as exc:

            md['inf_unbd_info_enabled'] = False

            md['diagnostic_errors'].append({'operation': 'InfUnbdInfo=1', 'error': str(exc)})

        if budget.remaining() > 0.1:

            stats = {}

            for name in ('MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',

                         'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS', 'ObjCon'):

                if budget.remaining() <= 0:

                    skip('remaining_coefficient_statistics')

                    break

                optional_attr(name, stats, name)

            md['coefficient_statistics'] = stats

        else:

            skip('coefficient_statistics')



        if validate_only:

            result.update(status='VALIDATED', objective_value=None, variables={}, mip_gap=None, error=None)

            phase = 'validated'

            save()

            return



        result['error'] = 'Execution incomplete: the constructed exact model has not returned an optimization status.'

        save()

        warnings_seen = set()

        callback_errors = set()



        def callback(m, where):

            try:

                if where == gp.GRB.Callback.MESSAGE:

                    message = m.cbGet(gp.GRB.Callback.MSG_STRING).strip()

                    lower = message.lower()

                    if any(term in lower for term in ('warning', 'numerical', 'ill-condition', 'unstable', 'large matrix', 'large rhs', 'large objective', 'large bound', 'quad precision')):

                        if message not in warnings_seen:

                            warnings_seen.add(message)

                            md['numerical_warnings'].append(message)

                if time.monotonic() >= budget.work_deadline:

                    m.terminate()

            except Exception as exc:

                text = type(exc).__name__ + ': ' + str(exc)

                if text not in callback_errors:

                    callback_errors.add(text)

                    md['diagnostic_errors'].append({'operation': 'callback', 'error': text})



        def snapshot():

            raw = int(model.Status)

            result['status'] = status_name(gp.GRB, raw)

            md['raw_status'] = raw

            md['sol_count'] = int(model.SolCount)

            optional_attr('Runtime', md, 'last_optimization_runtime_seconds')

            result['objective_value'] = None

            result['mip_gap'] = None

            result['variables'] = {}

            result['error'] = None

            for key in ('constr_vio', 'bound_vio', 'int_vio'):

                md.pop(key, None)

            if model.SolCount > 0:

                result['objective_value'] = finite_or_none(model.ObjVal)

                if model.IsMIP:

                    try:

                        result['mip_gap'] = finite_or_none(model.MIPGap)

                    except gp.GurobiError as exc:

                        md['diagnostic_errors'].append({'operation': 'MIPGap', 'error': str(exc)})

                result['validation']=_validation.audit_gurobi_model(model)

                if not result['validation']['passed']:result['status']='validation_failed'

                result['decision_values']={v.VarName:v.X for v in model.getVars()}

                all_values = model.getAttr('X', model.getVars())

                pos = 0

                encoded = {}

                for name, variables in V.items():

                    entries = []

                    for key in variables:

                        index = list(key)

                        if name in ('G', 'U'):

                            index[0] = c['sets.I'][index[0] - 1]

                        value = finite_or_none(all_values[pos])

                        if value is None:

                            raise RuntimeError('Gurobi returned a nonfinite incumbent variable value.')

                        entries.append({'index': index, 'value': value})

                        pos += 1

                    encoded[name] = entries

                result['variables'] = encoded

                for attribute, key in (('ConstrVio', 'constr_vio'), ('BoundVio', 'bound_vio'), ('IntVio', 'int_vio')):

                    if budget.remaining() > 0:

                        optional_attr(attribute, md, key)

                    else:

                        skip('quality_' + key)

            save()



        phase = 'optimization'

        budget.check()

        model.Params.TimeLimit = budget.remaining()

        md['initial_optimization_time_limit_seconds'] = float(model.Params.TimeLimit)

        model.optimize(callback)

        phase = 'optimization_status_returned'

        snapshot()



        if result['status'] == 'INF_OR_UNBD':

            md['initial_status'] = {'raw_status': md['raw_status'], 'status': result['status']}

            if budget.remaining() > 0.1:

                phase = 'status_recheck'

                recheck = {'reason': 'Disambiguate INF_OR_UNBD on the unchanged model',

                           'parameter_changes': {'DualReductions': 0},

                           'raw_status': None, 'status': None, 'incumbent_found': None}

                md['status_rechecks'].append(recheck)

                model.Params.DualReductions = 0

                model.reset()

                model.Params.TimeLimit = budget.remaining()

                recheck['parameter_changes']['TimeLimit'] = float(model.Params.TimeLimit)

                save()

                model.optimize(callback)

                recheck.update(raw_status=int(model.Status), status=status_name(gp.GRB, int(model.Status)), incumbent_found=bool(model.SolCount > 0))

                phase = 'status_recheck_returned'

                snapshot()

            else:

                skip('INF_OR_UNBD_status_recheck')



        if result['status'] == 'INFEASIBLE':

            if budget.remaining() > 0.1:

                phase = 'iis_computation'

                model.Params.TimeLimit = budget.remaining()

                md['iis_time_limit_seconds'] = float(model.Params.TimeLimit)

                save()

                try:

                    model.computeIIS(callback)

                    if budget.remaining() > 0:

                        constraints = model.getConstrs()

                        flags = model.getAttr('IISConstr', constraints)

                        names = model.getAttr('ConstrName', constraints)

                        md['iis_constraint_names'] = [name for name, flag in zip(names, flags) if flag]

                        variables = model.getVars()

                        names = model.getAttr('VarName', variables)

                        lower = model.getAttr('IISLB', variables)

                        upper = model.getAttr('IISUB', variables)

                        md['iis_variable_bounds'] = [

                            {'variable': name, 'lower_bound': bool(lb), 'upper_bound': bool(ub)}

                            for name, lb, ub in zip(names, lower, upper) if lb or ub

                        ]

                        optional_attr('IISMinimal', md, 'iis_minimal')

                    else:

                        skip('iis_membership_collection')

                except gp.GurobiError as exc:

                    md['diagnostic_errors'].append({'operation': 'computeIIS', 'error': str(exc)})

            else:

                skip('iis_computation')



        if result['status'] == 'UNBOUNDED':

            if budget.remaining() <= 0.1:

                skip('unbounded_ray_extraction')

            elif not model.IsMIP:

                try:

                    variables = model.getVars()

                    rays = model.getAttr('UnbdRay', variables)

                    names = model.getAttr('VarName', variables)

                    md['unbounded_ray'] = {name: finite_or_none(value) for name, value in zip(names, rays)}

                except gp.GurobiError as exc:

                    md['diagnostic_errors'].append({'operation': 'UnbdRay', 'error': str(exc)})

            else:

                md['unbounded_ray_unavailable_reason'] = 'Native UnbdRay is unavailable for a model with integer variables; no relaxation was substituted.'

        phase = 'complete'

        save()

    except Exception as exc:

        result['status'] = 'ERROR'

        result['error'] = type(exc).__name__ + ': ' + str(exc)

        md['exception_traceback'] = traceback.format_exc()

        md['failure_phase'] = phase

        if isinstance(exc, BudgetExceeded):

            skip('unfinished_' + phase)

        if model is not None:

            try:

                md['raw_status'] = int(model.Status)

            except Exception:

                pass

        phase = 'error'

        save()

    finally:

        # Disposal is also covered by the supervising process's deadline.

        if model is not None:

            try:

                model.dispose()

            except Exception:

                pass

        if env is not None:

            try:

                env.dispose()

            except Exception:

                pass





def positive_seconds(text):

    value = float(text)

    if not math.isfinite(value) or value <= 0:

        raise argparse.ArgumentTypeError('--time-limit must be a finite positive number of seconds.')

    return value







def solve(data):
    if data.get('portfolio_assembly')=='sparse_units_v1':
        from portfolio_model import solve_portfolio
        from generator_support import native_recipe
        return solve_portfolio(data,sys.modules[__name__],native_recipe)

    """Solve supplied data in this process, without watchdog child serialization."""

    import gurobipy as gp

    budget = Budget(time.monotonic(), 3600.0)

    c = validate(data, budget)

    model, variables = build_model(gp, c, budget, None)

    model.Params.TimeLimit = 3600

    model.Params.MIPGap = 0.0

    model.optimize()

    validation=_validation.audit_gurobi_model(model) if model.SolCount else None

    answer = {'status': 'validation_failed' if validation is not None and not validation['passed'] else status_name(gp.GRB, int(model.Status)).lower(),

              'validation':validation,'decision_values':{v.VarName:v.X for v in model.getVars()} if model.SolCount else {},

              'objective': float(model.ObjVal) if model.SolCount else None,

              'bound': finite_or_none(model.ObjBound),

              'gap': finite_or_none(model.MIPGap) if model.SolCount else None}

    model.dispose()

    return answer



def main():

    start = time.monotonic()

    parser = argparse.ArgumentParser(description=__doc__)

    parser.add_argument('--instance', required=True)

    parser.add_argument('--output', required=True)

    parser.add_argument('--time-limit', type=positive_seconds, required=True)

    parser.add_argument('--validate-only', action='store_true')

    args = parser.parse_args()

    if args.time_limit != 3600:parser.error("Current collection requires3600seconds per instance")

    output = os.path.abspath(args.output)

    directory = os.path.dirname(output)

    os.makedirs(directory, exist_ok=True)

    fd, stage = tempfile.mkstemp(prefix='.solver_checkpoint_', suffix='.json', dir=directory)

    os.close(fd)

    os.unlink(stage)

    process = None

    result = None

    watchdog_fired = False

    try:

        context = mp.get_context('spawn')

        process = context.Process(target=worker, args=(os.path.abspath(args.instance), stage, start, args.time_limit, args.validate_only))

        process.daemon = True

        process.start()

        process.join(max(0.0, start + args.time_limit - time.monotonic()))

        if process.is_alive():

            watchdog_fired = True

            process.terminate()

            process.join(0.25)

            if process.is_alive():

                process.kill()

                process.join(0.25)

        if os.path.exists(stage):

            with open(stage, 'r', encoding='utf-8') as stream:

                result = json.load(stream)

        else:

            result = base_result()

            result['error'] = 'Worker ended before a result checkpoint was available.'

        md = result['solver_metadata']

        md['worker_exit_code'] = process.exitcode

        md['wall_clock_watchdog_triggered'] = watchdog_fired

        md['requested_time_limit_seconds'] = args.time_limit

        md['budget_scope'] = 'Input loading, validation, construction, optimization, rechecks, IIS, ray and quality collection, and result serialization.'

        if watchdog_fired:

            md['diagnostics_skipped_due_to_budget'].append('unfinished_work_at_wall_clock_deadline')

            md['watchdog_note'] = 'Preserved the latest atomically committed result. No solver status or incumbent was fabricated.'

            if md['raw_status'] is None or result['status'] == 'ERROR':

                result['status'] = 'ERROR'

                result['error'] = 'Total execution budget exhausted. ' + str(result['error'])

            for check in md['status_rechecks']:

                if check['raw_status'] is None:

                    check['interrupted_by_wall_clock_watchdog'] = True

        elif process.exitcode != 0:

            result['status'] = 'ERROR'

            result['error'] = 'Worker exited abnormally with code {}. Last checkpoint error: {}'.format(process.exitcode, result['error'])

        # If startup was killed before input loading, recover only the exact ID,

        # never invent a root-level or default identifier. Do not reread a large

        # input after expiration: an unavailable ID remains null on this error.

        result['runtime_seconds'] = time.monotonic() - start

        atomic_json(output, result)

        return 1 if result['status'] == 'ERROR' else 0

    except Exception as exc:

        if result is None:

            result = base_result()

        result['status'] = 'ERROR'

        result['error'] = type(exc).__name__ + ': ' + str(exc)

        result['solver_metadata']['supervisor_traceback'] = traceback.format_exc()

        result['runtime_seconds'] = time.monotonic() - start

        atomic_json(output, result)

        return 1

    finally:

        if process is not None and process.is_alive():

            process.kill()

            process.join(0.25)

        if os.path.exists(stage):

            os.unlink(stage)





if __name__ == '__main__':

    mp.freeze_support()

    sys.exit(main())

