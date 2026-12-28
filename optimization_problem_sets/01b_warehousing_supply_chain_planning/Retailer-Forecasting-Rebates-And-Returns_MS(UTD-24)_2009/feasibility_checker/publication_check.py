"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def sales_grid(data,q,state):
    from fractions import Fraction as F
    q=F(q);first=data["demand"][state]["first"];n=data["demand"][state]["count"]
    k=max(0,min(n,int(q//1)-first+1))
    return (F(k*(2*first+k-1),2)+(n-k)*q)/n


class ContractViolation(ValueError):
    pass


def grid_contract_values(d,actions):
    from fractions import Fraction as F
    p,c,k,a=map(lambda f:F(str(d[f])),("p","c","k","lambda"));b=1-a
    pays={};profit={}
    for label,term in actions.items():
        q,r,t=[F(term[key]) for key in ("q","r","t")]
        if min(q,r,t)<0:raise ValueError("Negative contractual quantity, rebate or transfer")
        h,l=sales_grid(d,q,"H"),sales_grid(d,q,"L")
        qty={"H":h,"L":l,"N":a*h+b*l};pays[label]={key:(p+r)*y-t for key,y in qty.items()}
        profit[label]=t-c*q-r*qty[label]
    if set(actions)=={"N"}:
        v=pays["N"];rows=[v["N"]-a*max(0,v["H"])-b*max(0,v["L"])+k,v["N"]];obj=profit["N"]
    elif set(actions)=={"H","L"}:
        h,l=pays["H"],pays["L"];net=a*h["H"]+b*l["L"]-k
        rows=[h["H"]-l["H"],l["L"]-h["L"],h["H"],l["L"],net-h["N"],net-l["N"],net]
        obj=a*profit["H"]+b*profit["L"]
    else:raise ValueError("Unknown contract regime")
    if min(rows)<0:
        names=('IC','IR') if 'N' in actions else ('IC1','IC2','IR1','IR2','IC3','IC4','IR3')
        raise ContractViolation(f"{names[rows.index(min(rows))]}: negative exact slack {min(rows)} ({float(min(rows)):.12g})")
    return obj


def grid_sales_check(d,result,report=None):
    import base64,json,math,zlib
    import numpy as np
    from fractions import Fraction as F
    try:
        s=result.get("decisions",result.get("decision_variables",result.get("solution",result)))
        actions=s["actions"];obj=grid_contract_values(d,actions)
        n=sum(x["count"] for x in d["demand"].values())*len(actions)
        infl=zlib.decompressobj();raw=infl.decompress(base64.b64decode(s["realized_sales"],validate=True),8*n+1)
        if len(raw)!=8*n or not infl.eof or infl.unused_data or infl.unconsumed_tail:return False
        data=np.frombuffer(raw,dtype="<f8");i=0
        for label in sorted(actions):
            q=float(F(actions[label]["q"]))
            for typ in ("H","L"):
                start=d["demand"][typ]["first"];width=d["demand"][typ]["count"]
                expected=np.minimum(q,np.arange(start,start+width,dtype=float))
                if not np.allclose(data[i:i+width],expected,rtol=0,atol=1e-8):return False
                i+=width
        stated=s.get("objective",result.get("objective"))
        if stated is not None and not math.isclose(float(obj),float(stated),rel_tol=0,abs_tol=1e-7):
            return False
        if report is not None:
            report.update(objective=float(obj), objective_exact=str(obj), objective_verified=True)
        return True
    except (ValueError,TypeError,KeyError,OverflowError,zlib.error):return False

def check(instance_path, solution_path):
    data=json.loads(Path(instance_path).read_bytes())
    if data.get('grid_sales_layout')=='original-finite-demand-sales-v1':
        report={"method":"Original IC/IR, signal-dependent expected sales, and every realized sale"}
        report["passed"]=grid_sales_check(data,json.loads(Path(solution_path).read_bytes()),report)
        return report
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('publication_verifier.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        if report.get("passed") is True:
            for check in report.get("checks", []):
                if "selected_profit" in check:
                    report["objective_exact"] = check["selected_profit"]
                    break
        return report
