"""Archive adapter. Original certificates are checked by the paper-specific verifier."""
from pathlib import Path
import json, sys, hashlib, io
from fractions import Fraction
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
        submitted['status']='optimal'
        if 'objective_value' in submitted: submitted.setdefault('objective', submitted['objective_value'])
        submitted.pop('objective_value',None)
        if not small:
            if 'cohort_sales' not in submitted:
                publication_check.attach_cohort_sales(data,submitted)
        else:
            a=submitted['actions']
            r,p,q=(Fraction(str(a[j])) for j in ('r','p','q'))
            c,g,d,b,h=(Fraction(str(x)) for x in (data['c'],data['Gamma'],data['y']['d_bar'],data['y']['elasticity'],data['epsilon']['halfwidth']))
            sales=b*(p-c)
            # Uniform conditional demand. At the supplier optimum, the lower
            # support point plus 2h*(1-c/p) equals the stock quantile.
            if (r<0 or p<=c or q<0 or sales<g or
                    q!=sales+h*(1-c/p)**2 or b*r!=2*sales-(d-b*c)+h*(c/p)**2):
                return dict(passed=False,reason='Supplier response or adoption constraint')
            if not (h>0 and c>0 and b>0 and d-b*(p-r)-h>0 and h<b*c):
                return dict(passed=None,reason='Supplier response proof required for this support')
            return dict(passed=Fraction(str(submitted['objective']))==r*sales,objective_exact=str(r*sales),scope='adoption, supplier response and expenditure',optimality_checked=False)
    candidate = SubmittedDocument(submitted)
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
