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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='optimal_exact_all_histories'
    candidate = SubmittedDocument(submitted)
    res=publication_check.check(instance,candidate)
    if isinstance(res, dict) and res.get("passed") is True:
        for check in res.get("checks", ()):
            if not isinstance(check, dict):
                continue
            if "root_equity_exact" in check:
                value = Fraction(check["root_equity_exact"])
                res.update(objective_exact=str(value), objective=float(value))
            elif check.get("global_optimality_proven") and "optimal_equity_display_interval" in check:
                res["verified_objective_interval"] = check["optimal_equity_display_interval"]
    if isinstance(res,bool):
        return {'passed':res}
    return res
