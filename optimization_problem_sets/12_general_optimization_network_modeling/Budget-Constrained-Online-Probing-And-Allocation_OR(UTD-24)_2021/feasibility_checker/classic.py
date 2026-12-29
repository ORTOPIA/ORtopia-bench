"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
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
    variables = submitted.get("variables")
    actions_only = isinstance(variables,dict) and set(variables) in (
        {"algorithm2_periods"}, {"algorithm2_periods","online_policy"})
    if 'status' not in submitted or actions_only:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        v=submitted.get("variables")
        if actions_only:
            actions=v["algorithm2_periods"]
            if type(actions) is not list or len(actions)!=data["T"]:
                return dict(passed=False,category="format_error",reason="Expected one pair of actions per arrival")
            h,b=data["B_h"],data["B_p"]
            trajectory=data["trajectory"]
            total=0
            rewards = data.get("r")
            if rewards is None and data.get("metadata",{}).get("layout") == "dyadic_two_outcome_probing":
                n,seed = data["n"],data["metadata"]["seed"]
                if (data.get("reward_law") != {"encoding":"strict_signed_two_point_support_by_public_type","seed":seed}
                        or data.get("m") != 2 or n < 1):
                    raise ValueError("Unrecognized two-outcome probing law")
                den = 1 << (2*n-1).bit_length()
                def payoff(i,j):
                    if not (0 <= i < n and j in (0,1)):
                        raise ValueError("Type outside the registered support")
                    tick = ((i+seed)%n)/den
                    return (-2-tick,4+3*tick)[j]
            elif rewards is not None:
                def payoff(i,j):
                    return rewards[i][j]
            else:
                payoff = None
            for index,step in enumerate(actions):
                if type(step) is not dict or set(step)!={"first_action","second_action"}:
                    return dict(passed=False,category="format_error",reason="Ambiguous realized action row")
                first,second=step["first_action"],step["second_action"]
                if first not in ("a","p","r") or (second not in ("a","r") if first=="p" else second is not None):
                    return dict(passed=False,feasibility_passed=False,reason=f"Illegal probing sequence at arrival {index+1}")
                b-=first=="p"
                accepted=first=="a" or second=="a"
                h-=accepted
                if h<0 or b<0:
                    return dict(passed=False,feasibility_passed=False,reason=f"Budget exhausted at arrival {index+1}")
                if accepted and payoff is not None:
                    t=data["T"]-1-index
                    total+=payoff(trajectory["public_type"][t]-1, trajectory["subtype"][t]-1)
            claimed = submitted.get("objective_value",submitted.get("objective"))
            if "online_policy" not in v and claimed is not None and (type(claimed) not in (float,int) or payoff is None
                                        or abs(claimed-total)>1e-8):
                return dict(passed=False,feasibility_passed=True,objective_verified=False,
                            reason="Submitted path reward does not match the realized actions")
            # The execution alone is not an algorithm-2 optimal-face proof.
            return dict(passed=None,feasibility_passed=True,objective_verified=False,path_only=True,
                        realized_reward=total if payoff is not None else None,
                        remaining_acceptances=h,remaining_probes=b,
                        verification_scope="Realized first/second actions and both resource budgets",
                        reason="Budget-feasible execution; relaxed scores and the online rule are not certified.")
        for row in submitted['variables']['relaxed_values']:
            for event in row['optimal_face_events']:
                for test in event['four_tests']:
                    test.setdefault('status',{2:'OPTIMAL',3:'INFEASIBLE'}[test['raw_status']])
    candidate = SubmittedDocument(submitted)
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
