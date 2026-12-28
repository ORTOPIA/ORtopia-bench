from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal
import hashlib,importlib.util,json,math,sys
ROOT=Path(__file__).resolve().parent
def module(name):
    p=ROOT/name;spec=importlib.util.spec_from_file_location('_validate_'+p.stem,p);m=importlib.util.module_from_spec(spec)
    sys.path.insert(0,str(ROOT))
    try:spec.loader.exec_module(m)
    finally:sys.path.remove(str(ROOT))
    return m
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
    valid = stated is None or (type(stated) in (int,float) and math.isfinite(stated) and abs(stated-value)<=1e-7)
    return dict(passed=True, objective_recomputed=value) if valid else False


def explicit_feedback(d,s):
    """Check displayed initial prices and stock values against the full time feedback."""
    from decimal import localcontext
    rows=s['stock_levels'];rule=s['policy']
    if len(rows)!=d['q'] or any(r['q']!=k for k,r in enumerate(rows,1)):
        raise ValueError("Incomplete stock coverage")
    def close(t,a):
        return type(t) in (int,float) and math.isfinite(t) and abs(t-float(a))<=1e-10
    if rule['type']=='uniform_hjb_ode':
        law=d["valuation"]
        if law["family"]!="uniform" or d["q"]!=1:
            raise ValueError("Single-unit uniform law required")
        U=F(str(law["upper"]));W=U-F(str(law["lower"]))
        t=F(str(d["t"]));rate=F(str(d["lambda"]));a=rate*U/(4*W)
        if not (t>0 and rate>0 and 0<U<=2*W and
                {name:F(txt) for name,txt in rule["parameters"].items()}==dict(U=U,W=W,a=a,T=t)
                and rule["value"]=="J(s)=U*a*s/(1+a*s)" and rule["price"]=="p(s)=(U+J(s))/2"
                and rule["purchase_probability"]=="pi(s)=U/(2*W*(1+a*s))"
                and rule["time_variable"]=="remaining_time" and rule["zero_inventory"]["purchase_probability"]==0):
            raise ValueError("Unrecognized one-unit feedback")
        value=U*a*t/(1+a*t);price=(U+value)/2;prob=U/(2*W*(1+a*t))
        if not all(close(rows[0][key],v) for key,v in [('value',value),('initial_price',price),('initial_purchase_probability',prob)]):
            raise ValueError("Initial values differ from the feedback")
        if "value_interval" in rows[0]:
            lo,hi=map(F,rows[0]["value_interval"])
            if not lo<=value<=hi:raise ValueError("Value outside submitted interval")
        bounds=[str(value)]*2
    else:
        q,rate,t,scale=exp_inventory_inputs(d)
        if not (rule["lambda"]==rate and rule["mean"]==scale and rule["time_variable"]=="s = remaining selling time"
                and rule["normalizer"]=="Z(k,s) = sum_{j=0}^k (lambda*s/e)^j / j!"
                and rule["value"]=="V(k,s) = mean * ln(Z(k,s))"
                and rule["price"]=="p(k,s) = mean + V(k,s) - V(k-1,s) for k >= 1"
                and rule["purchase_probability"]=="pi(k,s) = Z(k-1,s)/(e*Z(k,s)) for k >= 1"
                and rule["zero_stock"]["purchase_probability"]==0):
            raise ValueError("Unrecognized exponential feedback")
        # Evaluate every prefix via the adjacent odds, independently of
        # the solver's accumulated sum. Recompute the objective by interval.
        with localcontext() as ctx:
            ctx.prec=35
            base=Decimal(str(scale));e=Decimal(1).exp()
            x=Decimal(str(rate))*Decimal(str(t))/e
            prev=Decimal(1);term=Decimal(1)
            for k,row in enumerate(rows,1):
                term=term*x/k;total=prev+term
                val=base*total.ln();pr=base*(1+(total/prev).ln())
                if not (close(row['value'],val) and close(row['initial_price'],pr)
                        and close(row['initial_purchase_probability'],prev/(e*total))):
                    raise ValueError(f"Incorrect feedback at stock {k}")
                prev=total
        lo,hi=exp_value_interval(d);bounds=[str(lo),str(hi)];value=(lo+hi)/2
    agrees=all(s.get(k) is None or close(s[k],value) for k in ('objective','objective_value'))
    return dict(passed=agrees,feasibility_passed=True,objective_verified=agrees,
                verified_objective_interval=bounds,objective_recomputed=float(value),
                verification_scope="Closed form time feedback and every inventory level")


def check(instance_path,solution_path):
    try:
        i=Path(instance_path);raw=i.read_bytes();d=json.loads(raw);v=json.loads(Path(solution_path).read_bytes())
        s=v.get('decisions',v.get('decision_variables',v.get('solution',v)))
        if not isinstance(s,dict):return False
        if isinstance(s.get("policy"),dict) and s["policy"].get("type") in ("uniform_hjb_ode","exponential_feedback"):
            return explicit_feedback(d,s)
        if d['valuation']['family']=='exponential':return exp_check(d,v)
        d=json.loads(raw,parse_float=Decimal);v=s.get('variables',s);bound=module('artifacts/analytic_certificate/uniform_optimality.py').solve(d)
        levels=bound['levels'];rows=v['stock_levels']
        statement='a_k(s)=U*u_k(x)/(2*(U-L)), price=U*(1-u_k(x)/2), x=lambda*U*s/(4*(U-L)); u_0=0, u_k(0)=1, du_k/dx=u_(k-1)^2-u_k^2. On [0,h], Pi(s;h)=-integral_s^h a_k(v)dv; extend by zero for s>h.'
        if v['policy'] not in (statement,{'family':'uniform_A115'}) or len(rows)!=len(levels):return False
        for row,true in zip(rows,levels):
            if row['stock']!=true['stock']:return False
            for key in ('value','initial_price','initial_purchase_probability','Pi_at_zero'):
                lo,hi=(F(row[key][k]) for k in ('lower','upper'));tl,th=(F(true[key][k]) for k in ('lower','upper'))
                if not lo<=tl<=th<=hi or hi-lo>max(F(1,10**8),th-tl):return False
        result = levels[-1]['value']
        if 'objective_value' in s and s['objective_value'] != result['display_midpoint']:
            return False
        return dict(passed=True, verified_objective_interval=[str(result['lower']), str(result['upper'])])
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
