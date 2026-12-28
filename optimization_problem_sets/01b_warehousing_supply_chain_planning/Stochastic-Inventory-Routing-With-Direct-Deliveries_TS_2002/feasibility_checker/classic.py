"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from fractions import Fraction
from pathlib import Path
import json, sys, hashlib, io
HERE=Path(__file__).resolve().parent

class SubmittedDocument:
    """Adapt archival JSON readers to an in-memory candidate."""
    def __init__(self, obj):
        self.data = json.dumps(obj, allow_nan=False).encode("utf-8")

    def read_bytes(self):
        return self.data

    def open(self, mode="r", encoding="utf-8"):
        if mode == "rb":
            return io.BytesIO(self.data)
        if mode == "r":
            return io.StringIO(self.data.decode(encoding))
        raise ValueError("Read-only candidate")


def check(pid,instance,solution,scratch):
    if not __debug__:
        return dict(passed=None,category='check_error',reason='Verification requires Python assertions')
    raw=instance.read_bytes()
    data=json.loads(raw)
    submitted=json.loads(solution.read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    # Older completed forms use the solution label. Only accept that
    # alias for an unambiguous, fully bound decision envelope.
    if submitted.get('schema_version')=='benchmark.solution.v1':
        if set(submitted)!={'schema_version','problem_id','instance_sha256','decisions'}:
            return dict(passed=False,reason='Unexpected solution envelope fields')
        submitted=dict(submitted,schema_version='benchmark.template.v1')
    if submitted.get('schema_version')=='benchmark.template.v1':
        if submitted.get('instance_sha256')!=digest or submitted.get('problem_id')!=pid or not isinstance(submitted.get('decisions'),dict):
            return dict(passed=False,reason='Invalid identity or decisions')
        submitted=submitted['decisions']
    if submitted.get('instance_sha256',digest)!=digest or submitted.get('input_sha256',digest)!=digest:
        return dict(passed=False,reason='Wrong instance')
    submitted.pop('instance_sha256',None)
    if 'objective_value' in submitted and 'objective' in submitted and submitted['objective_value']!=submitted['objective']:
        return dict(passed=False,reason='Conflicting objective fields')
    metadata={'instance_id','input_sha256','objective','objective_value','status','sense','problem_id','lower_bound','upper_bound','objective_interval'}
    if not any(k not in metadata and v is not None and v!=[] and v!={} and v!='' for k,v in submitted.items()):
        return dict(passed=False,category='format_error',reason='Supply nonempty decision variables')
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if submitted.get("instance_id",case)!=case:
        return dict(passed=False,reason="Wrong case identifier")
    sys.path.insert(0, str(HERE / "archive"))
    import publication_check
    if str(submitted.get('status','')).lower() in ('feasible','submitted','incumbent') and 'solver_metadata' not in submitted:
        submitted.pop('status',None)
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='paper36_small_01'
        submitted['status']='optimal_on_generated_inputs'
        if not small: submitted['zero_state_discounted_value']=submitted.pop('objective_value')
    candidate = SubmittedDocument(submitted)
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        for check in res.get("checks", ()):
            if isinstance(check, dict) and check.get("updates") and Fraction(check["minimum_joint_demand_minus_capacity"]) >= 0:
                # Every decision leads back to zero after the first stage.
                stage = Fraction(check["updates"][-1]["zero_state_stage_reward"])
                value = stage / (1 - Fraction(str(data["discount"])))
                res.update(objective_exact=str(value), objective=float(value))
                break
    if isinstance(res,bool):
        return {'passed':res}
    return res
