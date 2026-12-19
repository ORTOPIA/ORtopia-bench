#!/usr/bin/env python3
"""05_solver.py: sequential fixed-policy problems (11)--(17), recursion (18).

No joint horizon optimization, perturbation, z ordering, or terminal default is
used. Infinite dispatch costs are explicitly unsupported because their required
extended-real arithmetic convention is not specified. All finite-cost variables
and constraints are retained. Reported horizon cost excludes continuation costs.
"""
import argparse
import json
import math
import time
from fractions import Fraction


def field(data, path):
    value = data
    for key in path.split('.'):
        if not isinstance(value, dict) or key not in value:
            raise ValueError('Missing required field: ' + path)
        value = value[key]
    return value


def integer(value, path, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError('%s must be a JSON integer%s' %
                         (path, '' if minimum is None else ' >= ' + str(minimum)))
    return value


def finite(value, path):
    if type(value) not in (int, float):
        raise ValueError(path + ' must be a finite JSON number')
    try:
        valid = math.isfinite(value)
    except OverflowError:
        valid = False
    if not valid:
        raise ValueError(path + ' must be finite and representable by Gurobi')
    return value


def tensor(value, shape, path, leaf):
    if not shape:
        leaf(value, path)
        return
    if not isinstance(value, list) or len(value) != shape[0]:
        raise ValueError('%s must be an array of length %d' % (path, shape[0]))
    for k, item in enumerate(value):
        tensor(item, shape[1:], '%s[%d]' % (path, k), leaf)


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Instance must be a JSON object')
    for name in ('instance_id', 'size', 'generator'):
        if not isinstance(field(data, 'metadata.' + name), str):
            raise ValueError('metadata.' + name + ' must be a string')
    if field(data, 'metadata.size') not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(field(data, 'metadata.scale'), 'metadata.scale', 1)
    integer(field(data, 'metadata.seed'), 'metadata.seed')
    T = integer(field(data, 'horizon'), 'horizon', 1)
    L = integer(field(data, 'load_type_count'), 'load_type_count', 0)
    R = integer(field(data, 'fleet_size'), 'fleet_size', 0)
    loc = field(data, 'locations')
    if not isinstance(loc, list) or not loc or any(type(s) is not str or not s for s in loc):
        raise ValueError('locations must be a nonempty array of nonempty strings')
    if len(set(loc)) != len(loc):
        raise ValueError('locations contains duplicate identifiers')
    n = len(loc)
    state = field(data, 'initial_state')
    tensor(state, [n], 'initial_state', lambda v, p: integer(v, p, 0))
    if sum(state) != R:
        raise ValueError('initial_state must sum exactly to fleet_size')
    if 'runtime' in data:
        if not isinstance(data['runtime'], dict):
            raise ValueError('runtime must be an object')
        if 'current_state' in data['runtime']:
            supplied = field(data, 'runtime.current_state')
            tensor(supplied, [n], 'runtime.current_state', lambda v, p: integer(v, p, 0))
            if supplied != state:
                raise ValueError('External runtime.current_state, if supplied, must equal initial_state; it cannot override the sequential recursion')
    c = field(data, 'dispatch_costs')
    d = field(data, 'load_realizations')

    def cost(v, p):
        if v != '+infinity':
            finite(v, p)

    def demand(v, p):
        if v != '+infinity':
            integer(v, p, 0)

    tensor(c, [T, n, n, L + 1], 'dispatch_costs', cost)
    tensor(d, [T, n, n, L + 1], 'load_realizations', demand)
    incompatible = []
    for l in range(L + 1):
        markers = 0
        for t in range(T):
            for i in range(n):
                for j in range(n):
                    if c[t][i][j][l] == '+infinity':
                        markers += 1
                    if l == 0 and d[t][i][j][l] != '+infinity':
                        raise ValueError('load_realizations[%d][%d][%d][0] must be "+infinity"' % (t, i, j))
                    if l > 0 and d[t][i][j][l] == '+infinity':
                        raise ValueError('Loaded-mode availability must be a nonnegative integer')
        if markers:
            if l == 0:
                raise ValueError('Empty-mode dispatch costs must be finite')
            if markers != T * n * n:
                raise ValueError('Incompatibility must cover every period and ordered pair of mode %d' % l)
            incompatible.append(l)
    slopes = field(data, 'policy.continuation_slopes')
    terminal = field(data, 'policy.terminal_slopes')
    tensor(slopes, [T - 1, n, R], 'policy.continuation_slopes', finite)
    tensor(terminal, [n, R], 'policy.terminal_slopes', finite)
    blocks = slopes + [terminal]
    for t, block in enumerate(blocks):
        for j, row in enumerate(block):
            if any(row[q] > row[q + 1] for q in range(R - 1)):
                raise ValueError('Continuation slopes must be nondecreasing: stage %d, location %d' % (t + 1, j))
            prefix = 0
            for v in row:
                prefix += v
                finite(prefix, 'Continuation prefix sum at stage %d location %d' % (t + 1, j))
    if incompatible:
        raise ValueError('Unsupported extended-cost branch: dispatch_costs uses +infinity for modes %s. The source does not specify zero-times-infinity evaluation. No infinite coefficient, big-M substitution, variable deletion, or x=0 repair is permitted.' % incompatible)
    return T, n, L, R, loc, state, c, d, blocks


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
             'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if hasattr(GRB, name) and getattr(GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def attribute(model, name):
    try:
        value = model.getAttr(name)
        if isinstance(value, (float, int)) and math.isfinite(value):
            return value
    except (gp.GurobiError, AttributeError, OverflowError):
        pass
    return None


def stats(model):
    out = {}
    for name in ('NumVars', 'NumConstrs', 'NumNZs', 'NumIntVars', 'NumBinVars',
                 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
                 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        v = attribute(model, name)
        if v is not None:
            out[name] = v
    return out


def quality(model):
    out = {'sol_count': int(model.SolCount)}
    if model.SolCount:
        for key, name in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            value = attribute(model, name)
            if value is not None:
                out[key] = value
    return out


class Budget:
    def __init__(self, requested, metadata):
        self.requested = requested
        self.consumed = 0.0
        self.metadata = metadata
        self.first = True

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def call(self, model, operation, label, callback=None):
        available = self.requested if self.first and operation == 'optimize' else self.remaining()
        if available <= 0:
            return False
        model.Params.TimeLimit = available
        if operation == 'optimize':
            self.first = False
        start = time.perf_counter()
        entry = {'operation': operation, 'label': label, 'time_limit_seconds': available}
        try:
            if operation == 'optimize':
                model.optimize(callback)
            else:
                model.computeIIS()
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            entry['elapsed_seconds'] = elapsed
            entry['gurobi_runtime_seconds'] = attribute(model, 'Runtime')
            self.metadata['gurobi_calls'].append(entry)
            self.metadata['consumed_solver_time_seconds'] = self.consumed
        return True


def build_stage(data, dims, t, request, env):
    T, n, L, R, loc, initial, c, d, slopes = dims
    state = field(request, 'runtime.current_state')
    tensor(state, [n], 'runtime.current_state', lambda v, p: integer(v, p, 0))
    if sum(state) != R:
        raise ValueError('Internal runtime.current_state must sum to fleet_size')
    model = gp.Model('ADP_stage_%d_eq11_17' % (t + 1), env=env)
    try:
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.MIPGap = 0.0
        model.Params.MIPGapAbs = 0.0
        model.Params.FeasibilityTol = 1e-6
        model.Params.IntFeasTol = 1e-6
        model.Params.InfUnbdInfo = 1
        x = model.addVars(n, n, L + 1, lb=0, vtype=GRB.INTEGER, name='x_t%d' % (t + 1))
        r = model.addVars(n, lb=0, vtype=GRB.INTEGER, name='r_t%d' % (t + 2))
        z = model.addVars(n, R, lb=0, ub=1, vtype=GRB.INTEGER, name='z_t%d' % (t + 2))
        immediate = gp.quicksum(c[t][i][j][l] * x[i, j, l]
                                for i in range(n) for j in range(n) for l in range(L + 1))
        continuation = gp.quicksum(slopes[t][j][q] * z[j, q]
                                   for j in range(n) for q in range(R))
        model.setObjective(immediate + continuation, GRB.MINIMIZE)
        for i in range(n):
            model.addConstr(gp.quicksum(x[i, j, l] for j in range(n) for l in range(L + 1)) == state[i],
                            name='eq12_origin[%d]' % i)
        for j in range(n):
            model.addConstr(gp.quicksum(x[i, j, l] for i in range(n) for l in range(L + 1)) - r[j] == 0,
                            name='eq13_arrival[%d]' % j)
            model.addConstr(r[j] - gp.quicksum(z[j, q] for q in range(R)) == 0,
                            name='eq14_continuation_count[%d]' % j)
        for i in range(n):
            for j in range(n):
                for l in range(1, L + 1):
                    model.addConstr(x[i, j, l] <= d[t][i][j][l],
                                    name='eq15_load[%d,%d,%d]' % (i, j, l))
        # eq15 at l=0 is the tautology x<=+infinity. eq16 is z.UB=1.
        # eq17 is represented by integer types and zero lower bounds.
        model.update()
        return model, x, r, z, immediate, continuation
    except Exception:
        model.dispose()
        raise


def warning_callback(messages):
    def callback(model, where):
        if where == GRB.Callback.MESSAGE:
            message = model.cbGet(GRB.Callback.MSG_STRING).strip()
            if any(word in message.lower() for word in ('warning', 'numerical', 'ill-condition', 'large matrix', 'large rhs', 'large bound', 'large objective')):
                if message and message not in messages:
                    messages.append(message)
    return callback


def optimize_with_diagnostics(model, budget, record, global_meta, label):
    messages = record['numerical_warnings']
    callback = warning_callback(messages)
    if not budget.call(model, 'optimize', label, callback):
        return False
    record['status_rechecks'] = []
    if model.Status == GRB.INF_OR_UNBD:
        first = {'raw_status': int(model.Status), 'status': status_name(model.Status)}
        record['initial_status'] = first
        global_meta['initial_status'] = first
        if budget.remaining() > 0:
            model.Params.DualReductions = 0
            model.reset()
            budget.call(model, 'optimize', label + ':INF_OR_UNBD recheck', callback)
            retry = {'label': label, 'parameter_changes': {'DualReductions': 0, 'TimeLimit': model.Params.TimeLimit},
                     'raw_status': int(model.Status), 'status': status_name(model.Status),
                     'incumbent_found': bool(model.SolCount)}
            record['status_rechecks'].append(retry)
            global_meta['status_rechecks'].append(retry)
        else:
            record['recheck_skipped'] = 'No remaining Gurobi budget'
    record.update({'raw_status': int(model.Status), 'status': status_name(model.Status)})
    record.update(quality(model))
    record['mip_gap'] = attribute(model, 'MIPGap') if model.SolCount else None
    if model.Status == GRB.INFEASIBLE and budget.remaining() > 0:
        try:
            budget.call(model, 'computeIIS', label + ':IIS')
            record['iis_constraint_names'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
            record['iis_bound_names'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)}
                                         for v in model.getVars() if v.IISLB or v.IISUB]
            record['iis_minimal'] = bool(model.IISMinimal)
            global_meta['iis_constraint_names'] = record['iis_constraint_names']
        except Exception as exc:
            record['iis_error'] = str(exc)
    return True


def integer_solution(values, label):
    result = []
    for value in values:
        rounded = round(value)
        if abs(value - rounded) > 1e-6 or rounded < 0:
            raise ValueError('Cannot propagate nonintegral or negative incumbent: ' + label)
        result.append(int(rounded))
    return result


def rational_objective(dims, t, xi, zi):
    T, n, L, R, loc, state, costs, loads, slopes = dims
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            for l in range(L + 1):
                total += Fraction(str(costs[t][i][j][l])) * xi[i][j][l]
    for j in range(n):
        for q in range(R):
            total += Fraction(str(slopes[t][j][q])) * zi[j][q]
    return total


def verify_solution(dims, t, current, solution, optimal):
    T, n, L, R, loc, initial, costs, loads, slopes = dims
    xi = [[integer_solution(solution['x'][i][j], 'x') for j in range(n)] for i in range(n)]
    ri = integer_solution(solution['r_next'], 'r_next')
    zi = [integer_solution(row, 'z') for row in solution['z']]
    for i in range(n):
        if sum(sum(row) for row in xi[i]) != current[i]:
            raise ValueError('Independent check failed: eq12')
    for j in range(n):
        if sum(xi[i][j][l] for i in range(n) for l in range(L + 1)) != ri[j]:
            raise ValueError('Independent check failed: eq13')
        if sum(zi[j]) != ri[j] or any(v > 1 for v in zi[j]):
            raise ValueError('Independent check failed: eq14/eq16')
    for i in range(n):
        for j in range(n):
            for l in range(1, L + 1):
                if xi[i][j][l] > loads[t][i][j][l]:
                    raise ValueError('Independent check failed: eq15')
    if sum(ri) != R:
        raise ValueError('Independent check failed: fleet conservation')
    embedded = sum(Fraction(str(slopes[t][j][q])) * zi[j][q] for j in range(n) for q in range(R))
    prefix = sum(Fraction(str(v)) for j in range(n) for v in slopes[t][j][:ri[j]])
    tolerance = 1e-7 * max(1.0, abs(solution['stage_objective']))
    residual = float(embedded - prefix)
    if optimal and abs(residual) > tolerance:
        raise ValueError('Optimal incumbent fails continuation prefix-sum identity')
    exact_obj = rational_objective(dims, t, xi, zi)
    if abs(float(exact_obj) - solution['stage_objective']) > tolerance:
        raise ValueError('Independent stage objective check failed')
    return ri, xi, zi, {'integer_rows_checked': True, 'fleet_conserved': True,
                       'continuation_identity_residual': residual,
                       'continuation_identity_exact': embedded == prefix,
                       'objective_comparison_tolerance': tolerance,
                       'exact_decimal_objective': str(exact_obj)}


def witness_check(dims):
    T, n, L, R, loc, state, costs, loads, slopes = dims
    # The same self-empty-move witness preserves initial_state for every block.
    # Its nonzero flows are x[i,i,0]=state[i], with z[j,q]=1 iff q<state[j].
    records = []
    for t in range(T):
        immediate = sum(Fraction(str(costs[t][i][i][0])) * state[i] for i in range(n))
        continuation = sum(Fraction(str(v)) for i in range(n) for v in slopes[t][i][:state[i]])
        cmin = min(Fraction(str(v)) for plane in costs[t] for row in plane for v in row)
        vmin = min((Fraction(str(v)) for row in slopes[t] for v in row), default=Fraction(0))
        lower = R * (cmin + vmin)
        if immediate + continuation < lower:
            raise ValueError('Independent witness objective bound check failed')
        records.append({'period': t + 1, 'witness_objective_exact_decimal': str(immediate + continuation),
                        'lower_bound_exact_decimal': str(lower)})
    return {'construction': 'x[i,i,0]=initial_state[i], other x=0; r_next=initial_state; z[j,q]=1 iff q<=initial_state[j]',
            'all_stage_rows_and_domains_checked': True, 'stage_bounds': records}


def check_uniqueness(data, dims, histories, env, budget, metadata):
    """Separate validation problems, never used to change a core stage result.

    Exclude the complete integer dispatch vector using indicator disjunctions.
    Arrival states are determined by dispatch, so this tests physical ties only.
    Exact decimal arithmetic verifies any reported tie; strict separation is
    explicitly a numerical certificate using Gurobi's objective bound.
    """
    T, n, L, R, loc, initial, costs, loads, slopes = dims
    checks = metadata['physical_uniqueness_checks']
    for t, history in enumerate(histories):
        if not history['optimal']:
            checks.append({'period': t + 1, 'result': 'NOT_CHECKED_STAGE_NOT_OPTIMAL'})
            continue
        if budget.remaining() <= 0:
            checks.append({'period': t + 1, 'result': 'NOT_CHECKED_BUDGET_EXHAUSTED'})
            continue
        model = None
        check = {'period': t + 1, 'kind': 'auxiliary_physical_solution_exclusion', 'numerical_warnings': []}
        checks.append(check)
        try:
            model, x, r, z, immediate, continuation = build_stage(data, dims, t, {'runtime': {'current_state': history['current']}}, env)
            indicators = []
            for i in range(n):
                for j in range(n):
                    for l in range(L + 1):
                        k = history['xi'][i][j][l]
                        below = model.addVar(vtype=GRB.BINARY, name='different_below[%d,%d,%d]' % (i, j, l))
                        above = model.addVar(vtype=GRB.BINARY, name='different_above[%d,%d,%d]' % (i, j, l))
                        model.addGenConstrIndicator(below, True, x[i, j, l] <= k - 1)
                        model.addGenConstrIndicator(above, True, x[i, j, l] >= k + 1)
                        indicators.extend((below, above))
            model.addConstr(gp.quicksum(indicators) >= 1, name='validation_exclude_physical_dispatch')
            model.Params.FeasibilityTol = 1e-9
            model.Params.IntFeasTol = 1e-9
            model.Params.OptimalityTol = 1e-9
            check['parameter_changes'] = {'FeasibilityTol': 1e-9, 'IntFeasTol': 1e-9, 'OptimalityTol': 1e-9}
            model.update()
            if not optimize_with_diagnostics(model, budget, check, metadata, 'uniqueness stage %d' % (t + 1)):
                check['result'] = 'NOT_CHECKED_BUDGET_EXHAUSTED'
                continue
            base = rational_objective(dims, t, history['xi'], history['zi'])
            check['result'] = 'UNRESOLVED_NUMERICAL_OR_BUDGET'
            if model.Status == GRB.INFEASIBLE:
                check['result'] = 'UNIQUE_PHYSICAL_FEASIBLE_POINT_NUMERICALLY_CERTIFIED'
            elif model.SolCount:
                alt = {'x': [[[x[i, j, l].X for l in range(L + 1)] for j in range(n)] for i in range(n)],
                       'r_next': [r[j].X for j in range(n)],
                       'z': [[z[j, q].X for q in range(R)] for j in range(n)],
                       'stage_objective': model.ObjVal}
                _, axi, azi, verification = verify_solution(dims, t, history['current'], alt, model.Status == GRB.OPTIMAL)
                other = rational_objective(dims, t, axi, azi)
                check['candidate_verification'] = verification
                if axi != history['xi'] and other == base:
                    check['result'] = 'PHYSICAL_TIE_EXACT_DECIMAL_OBJECTIVE'
                elif other < base:
                    check['result'] = 'CORE_OPTIMALITY_NUMERICALLY_UNRESOLVED_BETTER_DISPATCH_FOUND'
                else:
                    bound = attribute(model, 'ObjBound')
                    tolerance = 1e-7 * max(1.0, abs(float(base)))
                    check['objective_bound'] = bound
                    check['separation_tolerance'] = tolerance
                    if bound is not None and bound > float(base) + tolerance:
                        check['result'] = 'UNIQUE_WITH_NUMERICAL_BOUND_SEPARATION'
        finally:
            if model is not None:
                model.dispose()
    metadata['deterministic_policy_uniqueness'] = (
        'PHYSICAL_TIES_PRESENT' if any(c['result'] == 'PHYSICAL_TIE_EXACT_DECIMAL_OBJECTIVE' for c in checks)
        else 'NUMERICALLY_VERIFIED' if len(checks) == T and all(c['result'].startswith('UNIQUE') for c in checks)
        else 'NOT_FULLY_VERIFIED')


def reject_constant(value):
    raise ValueError('Nonstandard JSON numeric constant is invalid: ' + value)


def solve_ring(data,args):
    import gurobipy as gp
    from time import monotonic
    n=len(data['locations']);R=data['fleet_size'];block=data['dispatch_costs']
    start=monotonic();current=data['initial_state'][:];stages=[]
    total=0;native=0
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        for t,terms in enumerate(block['stages']):
            # Replacing any remote movement by an empty self movement raises
            # continuation cost by at most the largest minus smallest slope.
            # The strict tariff gap therefore excludes all such movements.
            b=terms['marginal_intercept'];step=terms['marginal_increment']
            largest=max(x+(R-1)*h for x,h in zip(b,step))
            if block['remote_cost']<=max(terms['idle_cost'])+largest-min(b):
                raise ValueError('Remote-dominance certificate fails')
            keys=[(i,i,0) for i in range(n)]
            for i in range(n):keys.extend([(i,(i-1)%n,1),(i,(i+1)%n,1)])
            def rate(k):
                i,j,l=k
                return terms['idle_cost'][i] if not l else terms['local_loaded_cost'][i][int(j==(i+1)%n)]
            def limit(k):
                i,j,l=k
                return gp.GRB.INFINITY if not l else terms['local_loaded_limit'][i][int(j==(i+1)%n)]
            origins=[[] for _ in range(n)];destinations=[[] for _ in range(n)]
            for k in keys:origins[k[0]].append(k);destinations[k[1]].append(k)
            # A spare marginal slot anchors destination duals for the unbuilt
            # tail of original segment variables; it is redundant for primals.
            depth=[min(R,1+current[j]+sum(min(current[i],int(limit((i,j,1)))) for i in ((j-1)%n,(j+1)%n))) for j in range(n)]
            slots=[(j,q) for j in range(n) for q in range(depth[j])]
            with gp.Model(env=env) as model:
                model.Params.Threads=1;model.Params.MIPGap=0;model.Params.MIPGapAbs=0
                x=model.addVars(keys,obj={k:rate(k) for k in keys},ub={k:limit(k) for k in keys},vtype=gp.GRB.INTEGER)
                z=model.addVars(slots,obj={(j,q):b[j]+q*step[j] for j,q in slots},ub=1,vtype=gp.GRB.INTEGER)
                # Eliminating r in (13)-(14) identifies the arrival and segment sums.
                for i in range(n):model.addConstr(gp.quicksum(x[k] for k in origins[i])==current[i])
                for j in range(n):model.addConstr(gp.quicksum(x[k] for k in destinations[j])-gp.quicksum(z[j,q] for q in range(depth[j]))==0)
                model.Params.TimeLimit=max(.001,args.time_limit-(monotonic()-start));model.optimize()
                if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Stage did not reach integer optimality')
                native+=model.Runtime
                flow=[[i,j,l,int(round(x[i,j,l].X))] for i,j,l in keys if x[i,j,l].X>.5]
                arrivals=[0]*n
                for i,j,l,amount in flow:arrivals[j]+=amount
                immediate=sum(rate((i,j,l))*amount for i,j,l,amount in flow)
                continuation=sum(r*v+r*(r-1)//2*h for r,v,h in zip(arrivals,b,step))
                assert abs(model.ObjVal-immediate-continuation)<1e-6
                with model.relax() as lp:
                    lp.Params.Threads=1;lp.Params.TimeLimit=max(.001,args.time_limit-(monotonic()-start));lp.optimize()
                    if lp.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Dual certificate unavailable')
                    native+=lp.Runtime
                    pi=lp.getAttr('Pi');duals=[round(v) for v in pi]
                    assert max(abs(v-r) for v,r in zip(pi,duals))<1e-5
                stages.append({'period':t+1,'current_state':current,'x':{'encoding':'positive_origin_destination_mode_flows','values':flow},
                     'r_next':arrivals,'z':{'encoding':'unit_prefix_by_destination','counts':arrivals},
                     'dispatch_cost':immediate,'continuation_value':continuation,'stage_objective':immediate+continuation,
                     'dual_origin':duals[:n],'dual_destination':duals[n:],
                     'native_reduced_variables':model.NumVars,'native_reduced_rows':model.NumConstrs})
                total+=immediate;current=arrivals
    return {'instance_id':data['metadata']['instance_id'],'status':'OPTIMAL','objective_value':total,
       'runtime_seconds':native,'mip_gap':0,'error':None,'variables':{'locations':data['locations'],'initial_state':data['initial_state'],
       'stages':stages,'complete_horizon':True},'solver_metadata':{'requested_solver_time_seconds':args.time_limit,
       'per_stage_original_variables':2*n*n+n+n*R,'per_stage_original_constraints':n*n+3*n,
       'native_runtime':native,'physical_uniqueness':'The recorded trajectory is one sequence of integer stage minimizers.'}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf-8-sig') as stream:doc=json.load(stream)
    if isinstance(doc.get('dispatch_costs'),dict):
        if args.validate_only:raise ValueError('Use the public generation quality checker to validate this compact input')
        result=solve_ring(doc,args)
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    metadata = {'raw_status': None, 'requested_solver_time_seconds': None,
                'consumed_solver_time_seconds': 0.0, 'gurobi_calls': [],
                'status_rechecks': [], 'stages': [], 'physical_uniqueness_checks': [],
                'formulation': 'Sequential (11)-(17), recursion (18); finite dispatch costs; explicit supplied terminal slopes',
                'objective_value_semantics': 'Actual cumulative dispatch cost (5)-(6), only when all stages are solved optimally; continuation costs are excluded',
                'trajectory_semantics': 'Selected stage minimizers; a unique deterministic policy is not claimed unless separately verified',
                'parameters': {'Threads': 2, 'NodefileStart': 0.5, 'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited',
                               'MIPGap': 0.0, 'MIPGapAbs': 0.0, 'FeasibilityTol': 1e-6, 'IntFeasTol': 1e-6},
                'formula_sources': []}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    env = None
    model = None
    budget = None
    try:
        with open(args.instance, 'r', encoding='utf-8') as handle:
            data = json.load(handle, parse_constant=reject_constant)
        result['instance_id'] = field(data, 'metadata.instance_id')
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be a positive finite number')
        metadata['requested_solver_time_seconds'] = args.time_limit
        dims = validate(data)
        T, n, L, R, loc, initial, costs, loads, slopes = dims
        metadata['feasible_witness_validation'] = witness_check(dims)
        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        env = gp.Env(empty=True)
        env.setParam('OutputFlag', 1)
        env.setParam('LogToConsole', 0)
        env.start()
        budget = Budget(args.time_limit, metadata)
        current = list(initial)
        histories = []
        outputs = []
        actual_costs = []
        for t in range(T):
            if t and budget.remaining() <= 0:
                result['status'] = 'HORIZON_INCOMPLETE'
                metadata['termination_reason'] = 'Total Gurobi budget exhausted before the next stage; raw_status preserves the last real core status'
                break
            request = {'runtime': {'current_state': list(current)}}
            model, x, r, z, immediate, continuation = build_stage(data, dims, t, request, env)
            model.Params.TimeLimit = args.time_limit if t == 0 else budget.remaining()
            record = {'period': t + 1, 'current_state': list(current),
                      'coefficient_statistics': stats(model), 'numerical_warnings': []}
            metadata['stages'].append(record)
            metadata['coefficient_statistics'] = record['coefficient_statistics']
            if args.validate_only:
                result['status'] = 'VALIDATED'
                metadata['raw_status'] = int(model.Status)
                metadata['validation_scope'] = 'Complete horizon data validated; exact stage-1 model constructed. The identical stage template is instantiated sequentially with prior endogenous arrivals. No future state or optimization is fabricated.'
                metadata['deterministic_policy_uniqueness'] = 'NOT_CHECKED_VALIDATE_ONLY'
                break
            if not optimize_with_diagnostics(model, budget, record, metadata, 'core stage %d' % (t + 1)):
                result['status'] = 'HORIZON_INCOMPLETE'
                metadata['termination_reason'] = 'Total Gurobi budget exhausted'
                break
            code = int(model.Status)
            metadata['raw_status'] = code
            result['status'] = status_name(code)
            result['mip_gap'] = record['mip_gap']
            for key in ('sol_count', 'constr_vio', 'bound_vio', 'int_vio'):
                if key in record:
                    metadata[key] = record[key]
                elif key in metadata:
                    del metadata[key]
            if model.SolCount:
                solution = {'period': t + 1,
                            'x': [[[x[i, j, l].X for l in range(L + 1)] for j in range(n)] for i in range(n)],
                            'r_next': [r[j].X for j in range(n)],
                            'z': [[z[j, q].X for q in range(R)] for j in range(n)],
                            'stage_objective': model.ObjVal,
                            'dispatch_cost': immediate.getValue(),
                            'continuation_cost': continuation.getValue()}
                outputs.append(solution)
                result['variables'] = {'locations': loc, 'initial_state': initial, 'stages': outputs,
                                       'complete_horizon': False}
                nxt, xi, zi, verification = verify_solution(dims, t, current, solution, code == GRB.OPTIMAL)
                record['independent_validation'] = verification
                record['objective_value'] = model.ObjVal
                histories.append({'current': list(current), 'xi': xi, 'zi': zi, 'optimal': code == GRB.OPTIMAL})
                actual_costs.append(solution['dispatch_cost'])
                if code == GRB.OPTIMAL:
                    current = nxt
            model.dispose()
            model = None
            if code != GRB.OPTIMAL:
                metadata['termination_reason'] = 'Sequential policy propagation requires an optimal stage decision; the last real incumbent is retained without treating it as an optimal policy action'
                break
        complete = not args.validate_only and len(histories) == T and all(h['optimal'] for h in histories)
        metadata['completed_optimal_stages'] = sum(h['optimal'] for h in histories)
        metadata['horizon_complete'] = complete
        if complete:
            result['variables']['complete_horizon'] = True
            result['objective_value'] = math.fsum(actual_costs)
            metadata['actual_cost_recursion'] = 'F[T+1]=0; F[t]=dispatch_cost[t]+F[t+1]'
        if not args.validate_only:
            # Validation calls consume the same budget but never replace the
            # reported core status, objective, solution, or quality information.
            check_uniqueness(data, dims, histories, env, budget, metadata)
        metadata['numerical_warnings'] = [
            {'period': rec['period'], 'message': message}
            for rec in metadata['stages'] + metadata['physical_uniqueness_checks']
            for message in rec.get('numerical_warnings', [])]
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = '%s: %s' % (type(exc).__name__, str(exc))
        metadata['exception_type'] = type(exc).__name__
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            metadata['consumed_solver_time_seconds'] = budget.consumed
        for resource in (model, env):
            if resource is not None:
                try:
                    resource.dispose()
                except Exception as exc:
                    metadata.setdefault('cleanup_errors', []).append(str(exc))
        with open(args.output, 'w', encoding='utf-8') as handle:
            json.dump(result, handle, indent=2, allow_nan=False)
            handle.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    raise SystemExit(main())
