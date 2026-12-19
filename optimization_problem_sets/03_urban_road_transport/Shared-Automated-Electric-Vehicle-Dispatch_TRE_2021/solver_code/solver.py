#!/usr/bin/env python3
"""05_solver.py: full per-epoch binary MDPP assignment, equations (3)-(6).

Canonical objective:
    minimize V * sum_c sum_v C[v,c] * y[v,c]
             - sum_c H[c] * sum_v y[v,c].
Constraints:
    sum_c y[v,c] <= 1 for every vehicle v;
    sum_v y[v,c] <= 1 for every customer c;
    y[v,c] is binary for every Cartesian-product pair.

The objective coefficient V*C[v,c]-H[c] is collected algebraically.
Equation (7), x[c] = sum_v y[v,c], is output postprocessing. Equation (1)
and the road, charging, availability, queue, and rebalancing processes
are outside this snapshot optimization. No availability mask is added.

Usage:
    python 05_solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS
    python 05_solver.py --instance INPUT.json --output OUTPUT.json --time-limit SECONDS --validate-only
"""

import argparse
import json
import math
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


class InstanceError(ValueError):
    pass


def exception_text(exc):
    return f'{type(exc).__name__}: {exc}'


def required_path(data, path):
    """Resolve dotted paths as nested objects, never as literal dotted keys."""
    current = data
    traversed = []
    for part in path.split('.'):
        traversed.append(part)
        if not isinstance(current, dict):
            parent = '.'.join(traversed[:-1]) or '<root>'
            raise InstanceError(f'{parent} must be a JSON object')
        if part not in current:
            raise InstanceError(f'Missing required field: {path}')
        current = current[part]
    return current


def reject_nonfinite_constant(token):
    raise InstanceError(f'Invalid nonfinite JSON numeric token: {token}')


def require_integer(value, path, minimum=None):
    if type(value) is not int:
        raise InstanceError(f'{path} must be a JSON integer, excluding Boolean values')
    if minimum is not None and value < minimum:
        raise InstanceError(f'{path} must be >= {minimum}')
    return value


def require_schema_integer(value, path, minimum=None):
    # JSON Schema integer semantics also admit decimal tokens with integral value.
    if type(value) is int:
        integer = value
    elif isinstance(value, Decimal) and value.is_finite() and value == value.to_integral_value():
        integer = int(value)
    else:
        raise InstanceError(f'{path} must be an integer, excluding Boolean values')
    if minimum is not None and integer < minimum:
        raise InstanceError(f'{path} must be >= {minimum}')
    return integer


def require_nonnegative_number(value, path):
    if type(value) is int:
        finite = True
    elif isinstance(value, Decimal):
        finite = value.is_finite()
    else:
        raise InstanceError(f'{path} must be a finite JSON number, excluding Boolean values')
    if not finite or value < 0:
        raise InstanceError(f'{path} must be finite and nonnegative')
    return value


def require_nodes(value, path):
    if not isinstance(value, list):
        raise InstanceError(f'{path} must be an array')
    seen = set()
    for index, node in enumerate(value):
        if not isinstance(node, str) or not node:
            raise InstanceError(f'{path}[{index}] must be a nonempty string')
        if node in seen:
            raise InstanceError(f'{path} contains duplicate identifier {node!r}')
        seen.add(node)
    return value


def validate_instance(data):
    if not isinstance(data, dict):
        raise InstanceError('The instance root must be a JSON object')
    instance_id = required_path(data, 'metadata.instance_id')
    if not isinstance(instance_id, str):
        raise InstanceError('metadata.instance_id must be a string')
    size = required_path(data, 'metadata.size')
    if not isinstance(size, str) or size not in ('small', 'medium', 'large'):
        raise InstanceError('metadata.size must be small, medium, or large')
    require_schema_integer(required_path(data, 'metadata.scale'), 'metadata.scale', 1)
    require_schema_integer(required_path(data, 'metadata.seed'), 'metadata.seed')
    if not isinstance(required_path(data, 'metadata.generator'), str):
        raise InstanceError('metadata.generator must be a string')

    customers = require_nodes(required_path(data, 'customer_nodes'), 'customer_nodes')
    vehicles = require_nodes(required_path(data, 'vehicle_nodes'), 'vehicle_nodes')
    epoch = require_integer(required_path(data, 'epoch'), 'epoch')
    penalty = require_nonnegative_number(required_path(data, 'penalty'), 'penalty')
    waiting = required_path(data, 'waiting_time')
    costs = required_path(data, 'dispatch_cost')
    nc, nv = len(customers), len(vehicles)

    if not isinstance(waiting, list) or len(waiting) != nc:
        raise InstanceError(f'waiting_time must be an array of length {nc}')
    for j, value in enumerate(waiting):
        require_integer(value, f'waiting_time[{j}]', 0)

    if not isinstance(costs, list) or len(costs) != nv:
        raise InstanceError(f'dispatch_cost must have exactly {nv} rows')
    for i, row in enumerate(costs):
        if not isinstance(row, list) or len(row) != nc:
            raise InstanceError(f'dispatch_cost[{i}] must be an array of length {nc}')
        for j, value in enumerate(row):
            require_nonnegative_number(value, f'dispatch_cost[{i}][{j}]')

    # Node namespaces are separate. Empty sets are permitted. Metadata size
    # labels and the generation size plan do not impose assignment dimensions.
    return vehicles, customers, epoch, penalty, waiting, costs


def objective_coefficients(penalty, waiting, costs):
    """Collect V*C-H exactly before converting once to Gurobi binary64 input.

    Decimal JSON parsing and rational arithmetic avoid intermediate product
    overflow and cancellation. This does not scale or perturb the objective.
    Unrepresentable coefficients fail explicitly instead of being clipped.
    """
    weight = Fraction(penalty)
    coefficients = []
    for i, row in enumerate(costs):
        coefficient_row = []
        for j, cost in enumerate(row):
            exact = weight * Fraction(cost) - waiting[j]
            try:
                value = float(exact)
            except (OverflowError, ValueError) as exc:
                raise InstanceError(
                    f'Objective coefficient penalty*dispatch_cost[{i}][{j}]'
                    f'-waiting_time[{j}] cannot be represented as a finite '
                    f'Gurobi double; no scaling or data modification was applied. {exc}'
                ) from exc
            if not math.isfinite(value):
                raise InstanceError(f'Objective coefficient at [{i}][{j}] exceeds finite Gurobi double representation')
            if exact != 0 and value == 0.0:
                raise InstanceError(f'Nonzero objective coefficient at [{i}][{j}] underflows Gurobi double representation')
            coefficient_row.append(value)
        coefficients.append(coefficient_row)
    return coefficients


def status_name(raw_status, grb):
    names = (
        'LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
        'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
        'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
        'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
        'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE',
    )
    for name in names:
        if getattr(grb, name, None) == raw_status:
            return name
    return f'STATUS_{raw_status}'


def finite_number(value):
    try:
        value = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return value if math.isfinite(value) else None


def optional_numeric_attribute(model, name):
    try:
        return finite_number(model.getAttr(name))
    except Exception:
        # Optional diagnostic attributes can be unavailable for a model/status.
        return None


def model_statistics(model):
    counts = {}
    for name in ('NumVars', 'NumBinVars', 'NumIntVars', 'NumConstrs', 'DNumNZs'):
        value = optional_numeric_attribute(model, name)
        if value is not None:
            counts[name] = int(value)
    coefficients = {}
    for name in (
        'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
        'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS', 'ObjCon',
    ):
        value = optional_numeric_attribute(model, name)
        if value is not None:
            coefficients[name] = value
    return counts, coefficients


def parameter_snapshot(model, grb):
    result = {}
    for name in (
        'TimeLimit', 'Threads', 'NodefileStart', 'MemLimit', 'SoftMemLimit',
        'MIPGap', 'MIPGapAbs', 'DualReductions', 'InfUnbdInfo',
    ):
        try:
            value = getattr(model.Params, name)
        except Exception:
            continue
        if isinstance(value, (int, float)):
            if not math.isfinite(value) or (
                name in ('MemLimit', 'SoftMemLimit') and value >= grb.INFINITY
            ):
                value = 'unlimited'
        result[name] = value
    return result


class GurobiBudget:
    """Account only for wall time inside optimize and computeIIS calls."""

    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def call(self, operation, limit, action):
        record = {'operation': operation, 'time_limit_seconds': limit}
        self.calls.append(record)
        started = time.perf_counter()
        try:
            action()
        except Exception as exc:
            record['error'] = exception_text(exc)
            raise
        finally:
            elapsed = time.perf_counter() - started
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed
        return record


class WarningCollector:
    def __init__(self, grb):
        self.grb = grb
        self.messages = []
        self.errors = []
        self.seen = set()

    def __call__(self, model, where):
        if where != self.grb.Callback.MESSAGE:
            return
        try:
            message = model.cbGet(self.grb.Callback.MSG_STRING).strip()
            lower = message.lower()
            markers = (
                'warning', 'numerical', 'ill-condition', 'conditioning',
                'quad precision', 'violation', 'unscaled',
            )
            if message and any(marker in lower for marker in markers) and message not in self.seen:
                self.seen.add(message)
                self.messages.append(message)
        except Exception as exc:
            text = exception_text(exc)
            if text not in self.errors:
                self.errors.append(text)


def build_model(model, gp, coefficients, nv, nc):
    # All pairs are created, even when their coefficient is zero or positive.
    y = model.addVars(range(nv), range(nc), vtype=gp.GRB.BINARY, name='y')
    objective = gp.LinExpr()
    for i in range(nv):
        if nc:
            objective.addTerms(coefficients[i], [y[i, j] for j in range(nc)])
    model.setObjective(objective, gp.GRB.MINIMIZE)  # Equation (3).
    for i in range(nv):
        model.addConstr(
            gp.quicksum(y[i, j] for j in range(nc)) <= 1,
            name=f'vehicle_capacity[{i}]',  # Equation (4).
        )
    for j in range(nc):
        model.addConstr(
            gp.quicksum(y[i, j] for i in range(nv)) <= 1,
            name=f'customer_capacity[{j}]',  # Equation (5).
        )
    # Binary variable declarations above implement equation (6).
    # Empty-sum capacity rows are retained when one index set is empty.
    model.update()
    return y


def optimization_information(model, grb):
    raw = int(model.getAttr('Status'))
    count = int(model.getAttr('SolCount'))
    return {
        'raw_status': raw,
        'status': status_name(raw, grb),
        'sol_count': count,
        'incumbent_found': count > 0,
        'gurobi_runtime_seconds': optional_numeric_attribute(model, 'Runtime'),
    }


def capture_solution(model, y, nv, nc, result):
    metadata = result['solver_metadata']
    count = int(model.getAttr('SolCount'))
    metadata['sol_count'] = count
    metadata['last_optimization_runtime_seconds'] = optional_numeric_attribute(model, 'Runtime')
    result['objective_value'] = None
    result['variables'] = {}
    result['mip_gap'] = None
    for key in ('constr_vio', 'bound_vio', 'int_vio'):
        metadata[key] = None
    if count <= 0:
        return

    values = []
    for i in range(nv):
        row = [float(y[i, j].getAttr('X')) for j in range(nc)]
        if any(not math.isfinite(value) for value in row):
            raise RuntimeError('Gurobi returned a nonfinite assignment value for an incumbent')
        values.append(row)
    controls = [math.fsum(values[i][j] for i in range(nv)) for j in range(nc)]
    # Do not round an incumbent or manufacture binary values from tolerances.
    result['variables'] = {'y': values, 'x': controls}
    result['objective_value'] = finite_number(model.getAttr('ObjVal'))
    result['mip_gap'] = optional_numeric_attribute(model, 'MIPGap')
    for key, attribute in (
        ('constr_vio', 'ConstrVio'),
        ('bound_vio', 'BoundVio'),
        ('int_vio', 'IntVio'),
    ):
        metadata[key] = optional_numeric_attribute(model, attribute)


def diagnose_infeasibility(model, callback, budget, metadata):
    remaining = budget.remaining()
    if remaining <= 0.0:
        metadata['diagnostic_skips'].append({
            'operation': 'computeIIS',
            'reason': 'No Gurobi computation budget remains',
        })
        return
    try:
        model.Params.TimeLimit = remaining
        budget.call('computeIIS', remaining, lambda: model.computeIIS(callback))
    except Exception as exc:
        # IIS failure does not replace the optimization's real INFEASIBLE status.
        metadata['iis_error'] = exception_text(exc)

    # A time-limited IIS computation may expose partial diagnostic information.
    try:
        constraints = model.getConstrs()
        flags = model.getAttr('IISConstr', constraints)
        names = model.getAttr('ConstrName', constraints)
        metadata['iis_constraint_names'] = [name for name, flag in zip(names, flags) if flag]
    except Exception as exc:
        metadata['iis_constraint_read_error'] = exception_text(exc)
    try:
        variables = model.getVars()
        names = model.getAttr('VarName', variables)
        lower = model.getAttr('IISLB', variables)
        upper = model.getAttr('IISUB', variables)
        metadata['iis_lower_bound_variable_names'] = [name for name, flag in zip(names, lower) if flag]
        metadata['iis_upper_bound_variable_names'] = [name for name, flag in zip(names, upper) if flag]
    except Exception as exc:
        metadata['iis_bound_read_error'] = exception_text(exc)
    try:
        metadata['iis_minimal'] = bool(model.getAttr('IISMinimal'))
    except Exception:
        pass


def solve(args):
    metadata = {
        'solver': 'gurobipy',
        'formulation': 'Full binary MDPP vehicle-customer assignment, equations (3)-(6)',
        'formula_sources': [],
        'raw_status': None,
        'sol_count': None,
        'constr_vio': None,
        'bound_vio': None,
        'int_vio': None,
        'requested_solver_time_seconds': None,
        'consumed_solver_time_seconds': 0.0,
        'solver_time_accounting': 'Wall time inside optimize and computeIIS calls only',
        'status_rechecks': [],
        'diagnostic_skips': [],
        'gurobi_warnings': [],
    }
    result = {
        'instance_id': None,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': None,
        'mip_gap': None,
        'solver_metadata': metadata,
        'error': None,
    }
    model = None
    environment = None
    budget = None
    grb = None
    y = None
    nv = nc = 0

    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            data = json.load(handle, parse_float=Decimal, parse_constant=reject_nonfinite_constant)

        instance_id = required_path(data, 'metadata.instance_id')
        if not isinstance(instance_id, str):
            raise InstanceError('metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        vehicles, customers, epoch, penalty, waiting, costs = validate_instance(data)
        nv, nc = len(vehicles), len(customers)

        try:
            requested = float(args.time_limit)
        except (TypeError, ValueError, OverflowError) as exc:
            raise InstanceError('--time-limit must be a finite nonnegative number of seconds') from exc
        if not math.isfinite(requested) or requested < 0:
            raise InstanceError('--time-limit must be a finite nonnegative number of seconds')
        budget = GurobiBudget(requested)
        metadata['requested_solver_time_seconds'] = requested
        metadata['solver_calls'] = budget.calls
        metadata['variable_indexing'] = {
            'vehicle_nodes': vehicles,
            'customer_nodes': customers,
            'epoch': epoch,
            'y': 'y[i][j] follows vehicle_nodes[i] and customer_nodes[j]',
            'x': 'x[j] is the equation (7) column sum of returned y; an incumbent control is MDPP-optimal only when optimality is established',
        }
        coefficients = objective_coefficients(penalty, waiting, costs)
        metadata['objective_coefficient_construction'] = (
            'Exact rational collection of V*C-H from JSON numbers, followed by '
            'one binary64 conversion per coefficient; no objective scaling or perturbation'
        )

        # Direct Gurobi use; import/license failures are returned as ERROR.
        import gurobipy as gp
        from gurobipy import GRB
        grb = GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())

        environment = gp.Env(empty=True)
        environment.setParam('OutputFlag', 1)
        environment.setParam('LogToConsole', 0)
        environment.setParam('LogFile', '')
        environment.start()
        model = gp.Model('mdpp_full_binary_snapshot', env=environment)
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        # Gurobi's infinity sentinel explicitly leaves both memory limits unlimited.
        model.Params.MemLimit = GRB.INFINITY
        model.Params.SoftMemLimit = GRB.INFINITY
        model.Params.MIPGap = 0.0
        model.Params.MIPGapAbs = 0.0
        model.Params.TimeLimit = requested
        try:
            model.Params.InfUnbdInfo = 1
        except (gp.GurobiError, AttributeError) as exc:
            metadata['inf_unbd_info_configuration_warning'] = exception_text(exc)

        collector = WarningCollector(GRB)
        metadata['gurobi_warnings'] = collector.messages
        metadata['warning_capture_errors'] = collector.errors
        y = build_model(model, gp, coefficients, nv, nc)
        del coefficients
        counts, statistics = model_statistics(model)
        metadata['model_statistics'] = counts
        metadata['coefficient_statistics'] = statistics
        metadata['initial_parameters'] = parameter_snapshot(model, GRB)
        metadata['raw_status'] = int(model.getAttr('Status'))
        metadata['sol_count'] = int(model.getAttr('SolCount'))

        if args.validate_only:
            # This branch constructs the complete model and never optimizes.
            result['status'] = 'VALIDATED'
        else:
            # The first optimization receives the entire requested budget.
            model.Params.TimeLimit = requested
            call = budget.call('optimize', requested, lambda: model.optimize(collector))
            information = optimization_information(model, GRB)
            call.update(information)
            raw_status = information['raw_status']
            metadata['raw_status'] = raw_status

            if raw_status == GRB.INF_OR_UNBD:
                metadata['initial_status'] = {
                    'raw_status': raw_status,
                    'status': status_name(raw_status, GRB),
                }
                remaining = budget.remaining()
                if remaining > 0.0:
                    recheck = {
                        'reason': 'Disambiguate INF_OR_UNBD on the unchanged model',
                        'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                        'reset': True,
                        'raw_status': None,
                        'status': None,
                        'incumbent_found': None,
                    }
                    metadata['status_rechecks'].append(recheck)
                    try:
                        model.Params.DualReductions = 0
                        model.Params.TimeLimit = remaining
                        model.reset()
                        call = budget.call('optimize_status_recheck', remaining, lambda: model.optimize(collector))
                        information = optimization_information(model, GRB)
                        call.update(information)
                        recheck.update(information)
                        raw_status = information['raw_status']
                        metadata['raw_status'] = raw_status
                    except Exception as exc:
                        recheck['error'] = exception_text(exc)
                        try:
                            recheck.update(optimization_information(model, GRB))
                        except Exception:
                            pass
                        raise
                else:
                    metadata['diagnostic_skips'].append({
                        'operation': 'INF_OR_UNBD status recheck',
                        'reason': 'No Gurobi computation budget remains',
                    })

            result['status'] = status_name(raw_status, GRB)
            metadata['raw_status'] = raw_status
            capture_solution(model, y, nv, nc, result)
            if raw_status == GRB.INFEASIBLE:
                diagnose_infeasibility(model, collector, budget, metadata)

    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = exception_text(exc)
        if model is not None:
            try:
                metadata['raw_status'] = int(model.getAttr('Status'))
            except Exception:
                pass
            if y is not None and budget is not None and budget.calls:
                # Preserve any real incumbent exposed even after an exception.
                try:
                    capture_solution(model, y, nv, nc, result)
                except Exception as extraction_exc:
                    metadata['solution_extraction_error'] = exception_text(extraction_exc)
    finally:
        if budget is not None:
            metadata['consumed_solver_time_seconds'] = budget.consumed
            if budget.calls:
                result['runtime_seconds'] = budget.consumed
        if model is not None:
            if grb is not None:
                metadata['final_parameters'] = parameter_snapshot(model, grb)
            try:
                model.dispose()
            except Exception as exc:
                metadata['model_disposal_error'] = exception_text(exc)
        if environment is not None:
            try:
                environment.dispose()
            except Exception as exc:
                metadata['environment_disposal_error'] = exception_text(exc)
    return result


def solve_sector_dispatch(data,args):
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    tariff=data['dispatch_cost'];n=data['customer_nodes']['count']
    if data['customer_nodes']!=data['vehicle_nodes'] or n<4 or data['customer_nodes']['first']!=0:
        raise ValueError('Invalid sector counts')
    waits=np.asarray(data['waiting_time'],dtype=float)
    bands=np.asarray(tariff['local_costs'],dtype=float)
    penalty=float(data['penalty']);outside=float(tariff['outside_sector_cost'])
    if tariff['sector_offsets']!=[0,1,2] or waits.shape!=(n,) or bands.shape!=(3,n) or not np.all(np.isfinite(bands)) or not np.all(np.isfinite(waits)) or penalty<=0 or min(bands.min(),waits.min(),outside)<0 or penalty*outside<=waits.max():
        raise ValueError('Invalid tariffs or no remote dominance certificate')
    # Dropping a positive-cost remote assignment relaxes both capacity rows
    # and improves the minimized objective, so its variable is zero at optimum.
    sites=np.arange(n,dtype=np.int32)
    columns=3*n
    indices=np.empty(2*columns,dtype=np.int32);obj=np.empty(columns)
    for offset in (0,1,2):
        destinations=(sites+offset)%n
        idx=slice(offset*n,(offset+1)*n)
        obj[idx]=penalty*bands[offset]-waits[destinations]
        cells=indices[2*offset*n:2*(offset+1)*n].reshape(-1,2)
        cells[:,0]=sites;cells[:,1]=n+destinations
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=columns,numconstrs=2*n,obj=obj,
                          rhs=np.ones(2*n),sense=np.full(2*n,b'<',dtype='S1'),
                          vtype=np.full(columns,b'B',dtype='S1'),
                          constr_csc=(np.ones(2*columns),indices,2*np.arange(columns+1,dtype=np.int32))) as model:
            result={'instance_id':data['metadata']['instance_id'],'status':'VALIDATED','objective_value':None,'error':None,'variables':{},
                    'solver_metadata':{'model_statistics':{'NumVars':model.NumVars,'NumConstrs':model.NumConstrs,'NumNZs':model.NumNZs},
                                       'full_pair_set_size':n*n,'strictly_dominated_remote_columns':n*n-columns}}
            if not args.validate_only:
                model.Params.MIPGap=0;model.Params.MIPGapAbs=0;model.Params.TimeLimit=float(args.time_limit)
                model.optimize()
                if model.Status!=GRB.OPTIMAL or model.SolCount==0:raise RuntimeError(f'Unproved assignment, status {model.Status}')
                vals=np.asarray(model.getAttr('X'));selected=np.flatnonzero(vals>.5)
                served=np.zeros(n,dtype=np.int8)
                customer=np.full(n,-1,dtype=np.int32)
                for col in selected.tolist():
                    offset,driver=divmod(col,n);passenger=(driver+offset)%n
                    if served[passenger] or customer[driver]!=-1:raise RuntimeError('Invalid native matching')
                    served[passenger]=1;customer[driver]=passenger
                value=float(obj[selected].sum())
                if max(abs(value-model.ObjVal),abs(value-model.ObjBound))>1e-6:raise RuntimeError('Native bound or assignment mismatch')
                result.update(status='OPTIMAL',objective_value=value,mip_gap=model.MIPGap,runtime_seconds=model.Runtime,
                              variables={'x':served.tolist(),'y':{'encoding':'customer_by_vehicle','idle':-1,'customers':customer.tolist()}})
                result['solver_metadata'].update(raw_status=model.Status,native_bound=model.ObjBound,native_objective=model.ObjVal,native_runtime=model.Runtime)
            return result


def main():
    parser = argparse.ArgumentParser(description='Solve the full binary per-epoch MDPP assignment model.')
    parser.add_argument('--instance', required=True, help='Input instance JSON path')
    parser.add_argument('--output', required=True, help='Output result JSON path')
    parser.add_argument('--time-limit', required=True, help='Total Gurobi computation budget in seconds')
    parser.add_argument('--validate-only', action='store_true', help='Validate and construct without optimizing')
    args = parser.parse_args()
    with Path(args.instance).open(encoding='utf-8-sig') as stream:primary=json.load(stream)
    result=solve_sector_dispatch(primary,args) if isinstance(primary.get('vehicle_nodes'),dict) else solve(args)
    output_path = Path(args.output)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open('w', encoding='utf-8') as handle:
        json.dump(result, handle, ensure_ascii=False, allow_nan=False, indent=2)
        handle.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    raise SystemExit(main())
