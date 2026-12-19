"""Original polar AC equations and objective tests."""
import math

def finite_number(value):
    if type(value) not in (int, float) or not math.isfinite(value):
        raise ValueError('Expected a finite numeric objective/decision')
    return value


def finite_decisions(value):
    if isinstance(value, dict):
        for child in value.values(): finite_decisions(child)
    elif isinstance(value, list):
        # Paper 14 serializes each coordinate as {indices: [...], value: x}.
        for child in value:
            if isinstance(child, dict) and set(child)=={'indices','value'}:
                finite_number(child['value'])
            else:
                finite_decisions(child)
    else:
        finite_number(value)



def validate_solution(data, solution):
    if data.get('polar_grid_encoding')=='single_circuit_reactive_corridor_v1':
        from polar_shunt_corridor import replay
        return replay(data,solution)
    if not isinstance(solution, dict) or not isinstance(solution.get('variables'), dict) or not solution['variables']:
        raise ValueError('Solution must contain nonempty actual decision variables')
    objective = finite_number(solution.get('objective_value'))
    if solution.get('instance_id') != data.get('metadata', {}).get('instance_id'):
        raise ValueError('Solution and instance identifiers differ')
    finite_decisions(solution['variables'])
    fields = solution['variables']
    if isinstance(fields.get('v'), dict) or any(k.startswith('v[') for k in fields):
        from structured_submission import polar_dispatch
        states, extra = polar_dispatch(data, fields)
        if extra:
            raise ValueError('Nonzero decision outside the original grid domain: ' + str(next(iter(extra))))
        solution = {**solution, 'variables': states, 'decision_encoding': 'original_polar_states_by_condition_v1'}
    from alignment_contract import load_resolution,require_instance_contract
    from independent_original_validator import states_from_solver_result,validate
    resolution=load_resolution()
    require_instance_contract(data,resolution)
    if solution.get('decision_encoding')!='original_polar_states_by_condition_v1':
        for family, rows in solution['variables'].items():
            if not isinstance(rows,list): raise ValueError('Expected coordinate-list family '+family)
            indices=[tuple(row['indices']) for row in rows]
            if len(indices)!=len(set(indices)): raise ValueError('Duplicate solution coordinate in '+family)
    states=states_from_solver_result(data,solution)
    report=validate(data,states,resolution['semantics'],tolerance=1e-6)
    difference=abs(report['objective']-objective)
    objective_tolerance=1e-6*max(1,abs(report['objective']))
    report['objective_difference_from_native']=difference
    report['objective_tolerance']=objective_tolerance
    report['row_absolute_tolerance']=1e-6
    report['passed']=report['passed'] and difference<=objective_tolerance
    report['model_contract_sha256']=resolution['contract_sha256']
    report['original_solver_status'] = solution.get('status')
    report['reported_objective'] = objective
    report['no_api_no_gurobi_no_optimize'] = True
    report['reference_witness_used'] = False
    report['certifies'] = 'Original-model feasibility and objective agreement only; no optimality claim'
    return report
