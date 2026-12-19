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
    if data.get('ac_grid_storage')=='primitive_outage_ring_v1':
        from ac_ring439 import check439
        return check439(data,solution)
    if not isinstance(solution, dict) or not isinstance(solution.get('variables'), dict) or not solution['variables']:
        raise ValueError('Solution must contain nonempty actual decision variables')
    objective = finite_number(solution.get('objective_value'))
    if solution.get('instance_id') != data.get('metadata', {}).get('instance_id'):
        raise ValueError('Solution and instance identifiers differ')
    finite_decisions(solution['variables'])
    fields = solution['variables']
    if 'base' in fields or 'contingencies' in fields:
        from structured_submission import branch_dispatch
        if set(fields) != {'base', 'contingencies'} or set(fields['contingencies']) != set(data['raw']['contingencies']):
            raise ValueError('Invalid base or contingency keys')
        normalized = branch_dispatch(fields)
        # The native projector visits every mandatory coordinate. Track those
        # accesses so that an extra nonzero decision cannot disappear in projection.
        class TrackedCoordinates(dict):
            def __getitem__(self, label):
                used.add(label)
                return super().__getitem__(label)
        used = set()
        solution = {**solution, 'variables': TrackedCoordinates(normalized), 'decision_encoding': 'structured_ac_full'}

    from original_check import check,witness_from_native_result
    witness=witness_from_native_result(data,solution)
    if 'normalized' in locals():
        if any(value != 0 for label, value in normalized.items() if label not in used):
            raise ValueError('Nonzero decision outside original AC equipment and contingency domains')
    report=check(data,witness,tolerance=1e-6,enforce_generation_provenance=False)
    difference=abs(report['original_objective']-objective)
    report['objective_difference']=difference
    report['objective_absolute_tolerance']=1e-7
    report['passed']=report['passed'] and difference<=1e-7
    report['original_solver_status'] = solution.get('status')
    report['reported_objective'] = objective
    report['no_api_no_gurobi_no_optimize'] = True
    report['reference_witness_used'] = False
    report['certifies'] = 'Original-model feasibility and objective agreement only; no optimality claim'
    return report
