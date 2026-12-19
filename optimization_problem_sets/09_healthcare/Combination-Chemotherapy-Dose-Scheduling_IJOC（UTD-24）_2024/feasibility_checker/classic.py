from pathlib import Path
import json, sys, math, copy, importlib.util
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def check(pid,instance,solution,scratch):
    data=json.loads(instance.read_bytes())
    submitted=json.loads(solution.read_bytes())
    if submitted.get('schema_version')=='benchmark.template.v1':
        if not {'instance_sha256','problem_id','decisions'}<=submitted.keys():
            raise ValueError('Missing identity fields')
        submitted=submitted['decisions']
    submitted=dict(submitted)
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if case is not None:
        submitted.setdefault('instance_id',case)
    if submitted.get("instance_id")!=case:
        return dict(passed=False,reason="Wrong case identifier")
    if "objective_value" in submitted:
        submitted.setdefault("objective",submitted["objective_value"])
    submitted.pop('instance_sha256',None)
    v=submitted.get("variables",{})
    if "N_w" in v:
        if "NW" in v:raise ValueError("Duplicate variable block")
        v["NW"]=v.pop("N_w")
    return validate_solution(data,submitted)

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


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out: raise ValueError('Duplicate JSON key: '+str(key))
        out[key] = value
    return out


def read_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8-sig'), object_pairs_hook=unique_object,
        parse_constant=lambda value: (_ for _ in ()).throw(ValueError('Nonfinite JSON token: '+value)))


def validate_solution(data, solution):
    if not isinstance(solution, dict) or not isinstance(solution.get('variables'), dict) or not solution['variables']:
        raise ValueError('Solution must contain nonempty actual decision variables')
    objective = finite_number(solution.get('objective_value'))
    if solution.get('instance_id') != data.get('metadata', {}).get('instance_id'):
        raise ValueError('Solution and instance identifiers differ')
    finite_decisions(solution['variables'])
    from constraint_validation import check_nested
    report=check_nested(data,solution['variables'])
    difference=abs(report['objective_original']-objective)
    report['objective_difference']=difference
    report['objective_absolute_tolerance']=1e-6
    report['passed']=report['passed'] and difference<=1e-6
    report['original_solver_status'] = solution.get('status')
    report['reported_objective'] = objective
    report['no_api_no_gurobi_no_optimize'] = True
    report['reference_witness_used'] = False
    report['certifies'] = 'Original-model feasibility and objective agreement only; no optimality claim'
    return report


