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
    if set(submitted)=={'problem_id','instance_sha256','decisions'}:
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
    if 'status' not in submitted:
        submitted.setdefault('instance_id',case)
        small=case=='small_01'
        submitted['status']='certified_exact_equilibrium'
        import check_feasibility as verifier
        if not small:
            weights,_,_,costs,*_=verifier.diagonal_network(data)
            actions=submitted['actions']
            p=Fraction(actions['wholesale_price'])
            submitted.setdefault('producer_profits',[str((p-c)*Fraction(y)) for c,y in zip(costs,actions['manufacturer_outputs'],strict=True)])
            submitted.setdefault('dimensions',dict(variables=len(weights)+len(costs)+1,constraints_lower_bound=2*len(weights)+1))
        else:
            model=verifier.Instance(json.loads(raw,**verifier.JSON_OPTIONS),len(raw),[])
        
            def number(x):
                if type(x) not in (int,float):
                    raise ValueError('Expected a displayed numeric action')
                return Fraction(str(x))
            dy,dx,dv=verifier.read_actions(submitted['actions'],model,number,'actions')
            v=model.reference_prices
            # Each retailer faces an affine, clipped response. In the active
            # region the manufacturer's first-order condition is
            # y_i = (price-cost_i) * (-demand derivative).
            x=[[c.d[j]*max(0,c.b[j]-p) for c,p in zip(model.curves,v)] for j in range(model.n)]
            slopes=[sum(w for w,b in zip(c.d,c.b) if b>p) for c,p in zip(model.curves,v)]
            y=[[w*max(0,p-cost) for p,cost,w in zip(v,price,slopes)] for price in model.cost]
            for exact,displayed in [(y,dy),(x,dx),([v],[dv])]:
                for row,shown in zip(exact,displayed,strict=True):
                    if [Fraction(repr(float(q))) for q in row]!=shown:
                        return dict(passed=False,reason='Action differs from exact market response')
            verifier.shared(model,y,x,v,'equilibrium')
            profits = []
            for i in range(model.m):
                profit,upper,_=verifier.firm_values(model,y,v,i)
                profits.append(str(profit))
                if profit!=upper:
                    return dict(passed=False,reason='Profitable unilateral deviation')
            return dict(passed=True,verified_components=profits,scope='Rational market clearing, shared constraints and all manufacturer best responses')
    candidate = SubmittedDocument(submitted)
    res=publication_check.check(instance,candidate)
    if isinstance(res,bool):
        return {'passed':res}
    return res
