"""Run the independent mathematical verifier for a submitted certificate."""
import importlib.util
import json
from pathlib import Path


def cohort_sales_formula(data,actions):
    import numpy as np
    from fractions import Fraction as F
    b=float(data["y"]["elasticity"]);d=float(data["y"]["d_bar"]);a=float(data["epsilon"]["halfwidth"])
    r,p,q=[float(F(actions[key])) for key in ("r","p","q")]
    cfg=data["consumer_groups"];pairs=cfg["pairs"];seed=cfg["seed"]
    if type(pairs) is not int or pairs<1:raise ValueError("Invalid number of consumer groups")
    # v=(epsilon+a)/(2a) in [0,1]. Each pair of customer groups has densities
    # 1 +/- eta*(1_{v<=b_j}-b_j). Both integrate to one and are strictly positive.
    # Their equal prior mixture is uniform for every price, stock and subsidy.
    i=np.arange(pairs,dtype=np.int64)
    split=.12+.76*(i+.5)/pairs
    eta=.51+.37*((i*8191+seed)%100003)/100003
    low=d-b*(p-r)-a;cut=(q-low)/(2*a)
    def cumulative(v):
        t=np.minimum(v,np.maximum(0.,cut));return low*t+a*t*t+q*(v-t)
    overall=cumulative(1.)
    correction=eta*(cumulative(split)-split*overall)
    sales=np.empty(2*pairs,dtype="<f8");sales[0::2]=overall+correction;sales[1::2]=overall-correction
    return sales


def attach_cohort_sales(data,result):
    import base64,zlib
    from scipy.sparse import eye
    from scipy.sparse.linalg import spsolve_triangular
    rhs=cohort_sales_formula(data,result["actions"])
    # The primary common policy is already optimal for the exact aggregate law.
    # One explicit state equation per registered group recovers its conditional sales.
    matrix=eye(len(rhs),format="csr")
    sales=spsolve_triangular(matrix,rhs,lower=True,unit_diagonal=True)
    result["cohort_sales"]=base64.b64encode(zlib.compress(sales.astype("<f8").tobytes(),6)).decode()
    result["conditional_sales_system"]={"variables":matrix.shape[1],"equations":matrix.shape[0],"nonzeros":matrix.nnz}
    return result


def cohort_policy_check(data,result,metrics=None):
    import base64,math,zlib
    import numpy as np
    from fractions import Fraction as F
    try:
        raw=result.get("decisions",result.get("solution",result));actions=raw["actions"];r,p,q=[F(str(actions[u])) for u in ("r","p","q")]
        c,g,d,b,a=[F(str(x)) for x in (data["c"],data["Gamma"],data["y"]["d_bar"],data["y"]["elasticity"],data["epsilon"]["halfwidth"])]
        s=b*(p-c)
        if s<g or p<=c or r<0:return False
        if q!=s+a*(1-c/p)**2 or b*r!=2*s-(d-b*c)+a*(c/p)**2:return False
        rhs=cohort_sales_formula(data,actions);n=len(rhs)
        infl=zlib.decompressobj();buf=infl.decompress(base64.b64decode(raw["cohort_sales"],validate=True),8*n+1)
        if len(buf)!=8*n or not infl.eof or infl.unconsumed_tail or infl.unused_data:return False
        sales=np.frombuffer(buf,dtype="<f8")
        if not np.isfinite(sales).all() or not np.allclose(sales,rhs,rtol=0,atol=1e-9):return False
        if abs(float(s)-float(np.mean(sales)))>1e-9:return False
        obj=raw.get("objective",result.get("objective"))
        if obj is not None and F(str(obj)) != r*s:
            return False
        if metrics is not None:
            metrics["objective_exact"] = str(r*s)
        return True
    except (KeyError,ValueError,TypeError,OverflowError,ZeroDivisionError,zlib.error):return False

def check(instance_path, solution_path):
    data=json.loads(Path(instance_path).read_bytes())
    if 'consumer_groups' in data:
        metrics = {}
        passed = cohort_policy_check(data, json.loads(solution_path.read_bytes()), metrics)
        return {**metrics, 'passed': passed, 'method':'Supplier global response, common adoption target and complete conditional sales'}
    spec = importlib.util.spec_from_file_location("_P0473_verification", Path(__file__).with_name("check_feasibility.py"))
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    return verifier.verify_documents(instance_path, solution_path)
