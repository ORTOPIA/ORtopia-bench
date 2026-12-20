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
    from original_check import check as evaluate
    if not isinstance(submitted.get('variables'), dict) or not submitted['variables']:
        return dict(passed=False, category='format_error', reason='Missing decision variables')
    return evaluate(data, submitted['variables'], submitted.get('objective'))
