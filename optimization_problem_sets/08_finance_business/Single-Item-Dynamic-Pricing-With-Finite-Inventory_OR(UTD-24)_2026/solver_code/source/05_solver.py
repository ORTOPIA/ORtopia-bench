"""Run the continuous-time A115 certificate on bounded uniform inputs."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from time import perf_counter

ROOT=Path(__file__).resolve().parent
A=ROOT/"artifacts"/"analytic_certificate"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def check(ok, message):
    if not ok:
        raise ValueError(message)


def exp_inventory_inputs(data):
    import math
    q=data["q"];rate=float(data["lambda"]);t=float(data["t"]);scale=float(data["valuation"]["mean"])
    if type(q) is not int or q<1 or not all(math.isfinite(v) and v>0 for v in (rate,t,scale)):
        raise ValueError("Invalid exponential valuation or arrival process")
    if data["valuation"]["family"]!="exponential" or data["model"]!={"N":{"family":"poisson_process","rate":1}}:
        raise ValueError("Incorrect inventory process")
    return q,rate,t,scale


def exp_value_interval(data):
    from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
    q,_,_,_=exp_inventory_inputs(data)
    def side(lower):
        with localcontext() as ctx:
            ctx.prec=40;ctx.Emax=2000000;ctx.Emin=-2000000
            ctx.rounding=ROUND_FLOOR if lower else ROUND_CEILING
            ee=D(1).exp();divisor=ee.next_plus() if lower else ee.next_minus()
            x=D(str(data["lambda"]))*D(str(data["t"]))/divisor
            total=D(1);term=D(1)
            for j in range(1,q+1):
                term=(term*x)/D(j);total+=term
            lg=total.ln();lg=lg.next_minus() if lower else lg.next_plus()
            return D(str(data["valuation"]["mean"]))*lg
    return side(True),side(False)


def exp_solution(data):
    import base64,math,zlib
    import numpy as np
    q,rate,t,scale=exp_inventory_inputs(data)
    # Also cover every feedback coordinate at a strictly interior time.
    # Poisson arrivals have positive probability of reaching every remaining-stock state there.
    x=rate*(t/2)/math.e;fraction=1.;price=np.empty(q,dtype="<f8")
    for j in range(1,q+1):
        odds=x/j*fraction
        price[j-1]=scale*(1+math.log1p(odds));fraction=odds/(1+odds)
    lower,upper=exp_value_interval(data);objective=float((lower+upper)/2)
    return dict(instance_id=data["metadata"]["instance_id"],status="CERTIFIED_OPTIMUM_INTERVAL",objective_value=objective,
        variables=dict(policy={"family":"exponential_A115","pricing_rule":"r*(1+log(S_k(x)/S_(k-1)(x)))","clock":"time remaining","array_clock_fraction":"1/2"},
            stock_levels=base64.b64encode(zlib.compress(price.tobytes(),6)).decode("ascii")),
        certificate=dict(objective_lower=str(lower),objective_upper=str(upper),
            value_formula="J(k,s)=r*log(S_k(lambda*s/e)), S_k(x)=sum_(j=0)^k x^j/j!",
            bellman_identity="dJ_k/ds=lambda*r/e * S_(k-1)/S_k; price maximizes exp(-p/r)*(p+J_(k-1)-J_k).",
            boundary="J(0,s)=0 and J(k,0)=0",policy_scope="Every stock and remaining selling time, including states reached between sales."))


def exp_check(data,result):
    import base64,math,zlib
    import numpy as np
    from scipy.special import gammainc,gammaincc
    q,rate,t,scale=exp_inventory_inputs(data)
    candidate=result.get("decisions",result.get("decision_variables",result.get("solution",result)))
    values=candidate.get("variables",candidate);rule=values["policy"]
    inflater=zlib.decompressobj();raw=inflater.decompress(base64.b64decode(values["stock_levels"],validate=True),8*q+1)
    if len(raw)!=8*q or not inflater.eof or inflater.unconsumed_tail or inflater.unused_data:return False
    price=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(price).all() or np.any(price<0):return False
    if rule.get("family")=="constant_price":
        ask=rule["price"]
        if type(ask) not in (int,float) or not math.isfinite(ask) or ask<0 or np.max(np.abs(price-ask))>1e-9:return False
        mu=rate*t*math.exp(-ask/scale)
        # The lower regularized gamma directly gives Pr(Poisson(mu)>=q).
        # Complementing its near-one counterpart would erase rare sales.
        expected=mu*(gammaincc(q-1,mu) if q>1 else 0.)+q*gammainc(q,mu)
        value=float(ask*expected)
    else:
        needed={"family":"exponential_A115","pricing_rule":"r*(1+log(S_k(x)/S_(k-1)(x)))","clock":"time remaining","array_clock_fraction":"1/2"}
        if rule!=needed:return False
        excess=price/scale-1
        x=rate*t/(2*math.e)
        # exp(delta_j)-1=(x/j)*(1-exp(-delta_(j-1))). This checks all submitted
        # coordinates independently of the forward odds recursion used by the solver.
        if abs(excess[0]-math.log1p(x))>1e-10:return False
        expected=np.log1p(x/np.arange(2,q+1)*(-np.expm1(-excess[:-1])))
        if np.max(np.abs(excess[1:]-expected),initial=0.)>1e-10:return False
        x=rate*t/math.e;tail=gammaincc(q+1,x)
        if tail>1e-250:value=scale*(x+math.log(tail))
        else:
            lower,upper=exp_value_interval(data);value=float((lower+upper)/2)
    stated=candidate.get("objective_value",result.get("objective_value"))
    return stated is None or (type(stated) in (int,float) and math.isfinite(stated) and abs(stated-value)<=1e-7)


def run(instance):
    start=perf_counter()
    backend=A/"uniform_optimality.py"
    model=ROOT/"02_mathematical_model.tex"
    proof=A/"uniform_certificate.md"
    data=read(instance)
    if data['valuation']['family']=='exponential':return exp_solution(data)
    name=data.get("metadata",{}).get("instance_id",instance.stem)
    with tempfile.TemporaryDirectory() as scratch:
        dst=Path(scratch)/"certificate.json"
        subprocess.run([sys.executable,"-I","-B",str(backend),"--instance",str(instance),
                        "--output",str(dst)],check=True,timeout=180)
        certificate_sha=sha(dst)
        cert=read(dst)
    check(cert["input_sha256"]==sha(instance) and cert["solver_sha256"]==sha(backend),
          "Computed certificate provenance differs")
    q=data["q"]
    levels=cert["levels"]
    check([level["stock"] for level in levels]==list(range(1,q+1)), "Incomplete inventory coverage")
    exact=levels[-1]["value"]
    lo,hi=Fraction(exact["lower"]),Fraction(exact["upper"])
    check(0<=lo<=hi,"Invalid top-level enclosure")
    return dict(instance_id=name,status="CERTIFIED_OPTIMUM_INTERVAL",objective_value=exact["display_midpoint"],
        variables={"stock_levels":levels,"zero_stock_value":cert["q0_value"],
            "policy":"a_k(s)=U*u_k(x)/(2*(U-L)), price=U*(1-u_k(x)/2), x=lambda*U*s/(4*(U-L)); u_0=0, u_k(0)=1, du_k/dx=u_(k-1)^2-u_k^2. On [0,h], Pi(s;h)=-integral_s^h a_k(v)dv; extend by zero for s>h."},
        runtime_seconds=perf_counter()-start,mip_gap=None,error=None,
        solver_metadata={"method":"rational enclosures of the analytic A115 continuous-time optimum",
            "exact_paper_model":True,"native_gurobi":False,"native_calls":0,"scope":"uniform valuation family with 0<=2L<=U, positive width",
            "objective_display_kind":"interval midpoint","objective_lower":str(lo),"objective_upper":str(hi),
            "objective_absolute_interval_width":str(hi-lo),"source_sha256":sha(model),
            "instance_sha256":sha(instance),"scientific_certificate_sha256":certificate_sha,
            "certificate_solver_sha256":sha(backend),"proof_sha256":sha(proof),
            "entrypoint_sha256":sha(Path(__file__)),"certificate_parameters":cert["certificate"]})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--time-limit",type=float, help="Host compatibility; no native optimizer budget is consumed")
    args=parser.parse_args()
    result=run(args.instance)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n",encoding="utf-8")
