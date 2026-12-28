"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('verify_solution.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        if report.get('passed'):
            from fractions import Fraction as F
            for item in report.get('checks',[]):
                if item.get('test')=='Rational workload feedback, HJB and lift':
                    report.update(objective_exact=item['value_exact'],objective=float(F(item['value_exact'])),
                                  verification_scope='Rational feedback and physical class decisions')
                if item.get('capacity_multiplier_verified') is False:
                    report.update(passed=False,feasibility_passed=True,optimality_passed=None,
                                  reason='Price and demand decisions feasible; reported SKU capacity multiplier is inconsistent')
        return report

import math
def product_groups(data):
    import numpy as np
    from fractions import Fraction as F
    group=data['product_catalog'];proj=data['aggregate_projection']
    if data['instance_id']!=proj['instance_id'] or len(group)!=proj['I']:raise ValueError('bad SKU projection')
    hats=[F(x) for x in proj['derived']['lambda_hat']]
    rows=[]
    for i,(g,base) in enumerate(zip(group,hats,strict=True)):
        n,a,b=[g[f] for f in ('goods','first_potential_weight','potential_increment')]
        if not all(type(x) is int for x in (n,a,b)) or not (1<=n<=2000000 and a>0 and b>0):raise ValueError('invalid SKU potentials')
        total=n*(2*a+(n-1)*b)//2
        weights=(a+b*np.arange(n,dtype=float))/total
        rows.append((n,a,b,total,weights,base))
    return rows

def sku_market(case,limit):
    import gurobipy as gp
    import numpy as np
    from scipy.sparse import diags
    from fractions import Fraction as F
    rows=product_groups(case);p=case['aggregate_projection'];size=sum(x[0] for x in rows)
    N=F(p['derived']['Lambda']);rho=F(p['mu'][0])/N;P=F(p['price_ceiling'])
    # The normalized decision y_j=M*lambda_j/Lambda has order-one magnitude.
    potentials=np.concatenate([float(2*base*size/N)*weight for n,a,b,total,weight,base in rows])
    if case.get('price_response_layout')=='explicit_price_and_rate_v1':
        native=solve_sku_prices(potentials,P,rho,limit)
    else:
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.start()
            with gp.Model(env=env) as model:
                model.Params.SoftMemLimit=2.75;model.Params.TimeLimit=max(1,limit);model.Params.Threads=1;model.Params.Method=2;model.Params.BarConvTol=1e-10
                y=model.addMVar(size,lb=0,ub=potentials)
                model.addConstr(y.sum()==float(rho*size))
                q=diags(-float(P)/potentials,format='csr');lin=np.full(size,float(P))
                model.setMObjective(q,lin,0.0,y,y,y,gp.GRB.MAXIMIZE)
                model.optimize()
                if model.Status!=gp.GRB.OPTIMAL:raise ValueError('nominal shared-capacity SKU QP status '+str(model.Status))
                error=float(np.max(np.abs(y.X-potentials*float(rho)/2)))
                if error>1e-4:raise ValueError('native nominal dispatch violates exact KKT point')
                native={'variables':model.NumVars,'linear_constraints':model.NumConstrs,'quadratic_objective_nonzeros':model.NumQNZs,'nonzeros':model.NumNZs,'native_status':'OPTIMAL','native_runtime':str(model.Runtime)}
    rate=[]
    for n,a,b,total,weights,base in rows:
        rate.append({'goods':n,'format':'affine_rational','first':str(base*rho*a/total),'increment':str(base*rho*b/total)})
    fields={}
    if case.get('price_response_layout')=='explicit_price_and_rate_v1':
        fields['posted_prices_by_good']=[{'goods':n,'format':'common_quote','value':str(P*(1-rho/2))} for n,*rest in rows]
    return {**fields,'nominal_demand_by_good':rate,'capacity_price':str(P*(1-rho)*F(p['mu'][0])),
            'unconstrained_rate_rule':'half own demand intercept','class_lift':'proportional_to_own_market_potential',
            'nominal_QP':native}

def check_sku(data,result):
    from fractions import Fraction as F
    prec=data['aggregate_projection'];rows=product_groups(data);M=sum(x[0] for x in rows)
    p=F(prec['price_ceiling']);mu=F(prec['mu'][0]);N=F(prec['derived']['Lambda']);rho=mu/N
    out=result['sku_market'];rate=out['nominal_demand_by_good']
    if len(rate)!=len(rows) or F(out['capacity_price'])!=p*(1-rho)*mu:raise ValueError('market clear / capacity valuation')
    if out['class_lift']!='proportional_to_own_market_potential' or out['unconstrained_rate_rule']!='half own demand intercept':raise ValueError('SKU projection')
    tot=F(0)
    for rec,(n,a,b,normalization,weights,base) in zip(rate,rows,strict=True):
        if rec['goods']!=n:raise ValueError('missing nominal SKU rate')
        if rec['format']=='affine_rational':
            fst,inc=F(rec['first']),F(rec['increment'])
            denominator=math.lcm(fst.denominator,inc.denominator)
            u,v=int(fst*denominator),int(inc*denominator)
            nums=range(u,u+n*v,v) if v else (u for _ in range(n))
        else:
            if rec['format']!='common_denominator' or len(rec['numerators'])!=n:raise ValueError('SKU rate representation')
            denominator=rec['denominator'];nums=rec['numerators']
            if type(denominator) is not int or denominator<=0:raise ValueError('invalid SKU rate denominator')
        target=base*rho/normalization
        amount=0
        for j,q in enumerate(nums):
            if type(q) is not int or q<=0 or q*target.denominator!=denominator*target.numerator*(a+j*b):raise ValueError('violated SKU capacity-price stationarity')
            amount+=q
        tot+=F(amount,denominator)/mu
    if tot!=1:raise ValueError('shared dispatch exceeds or fails to use full capacity')
    if data.get('price_response_layout')=='explicit_price_and_rate_v1':
        check_nominal_prices(out.get('posted_prices_by_good'),rate,rows,p)
        q=out.get('nominal_QP')
        if q is not None and (q['variables'],q['linear_constraints'],q['quadratic_objective_nonzeros'])!=(2*M,M+1,M):
            raise ValueError('Explicit price-demand QP dimensions')
    else:
        q=out['nominal_QP']
        if (q['variables'],q['linear_constraints'],q['quadratic_objective_nonzeros'],q['native_status'])!=(M,1,M,'OPTIMAL'):raise ValueError('SKU QP dimensions')
    return {'exact_kkt_sku_count':M,'shared_capacity_utilization':str(tot),'strict_concavity':True,'aggregated_response':'sum of actual per-SKU nominal rates, scaled workloads and independent class diffusion variances equals all aggregate inputs of the separately verified HJB'}



def solve_sku_prices(potentials, price_ceiling, utilization, limit):
    """Solve the nominal revenue QP in posted prices and realized order rates."""
    import gurobipy as gp
    import numpy as np

    n = len(potentials)
    goods = np.arange(n, dtype=np.int32)
    price_cols = goods + n
    # y_j + u_j s_j = u_j, where s_j is the fraction of the ceiling price.
    # Only the y columns enter shared facility loading. Revenue is earned at the quoted price.
    indices = np.empty(3*n, dtype=np.int32)
    indices[:2*n:2], indices[1:2*n:2], indices[2*n:] = goods, n, goods
    coefficients = np.concatenate((np.ones(2*n), potentials))
    pointers = np.concatenate((2*goods, 2*n + np.arange(n+1, dtype=np.int32)))
    weights = float(price_ceiling)*potentials
    with gp.Env(params={"OutputFlag": 0}) as env, gp.loadModel(
        env=env, numvars=2*n, numconstrs=n+1, modelsense=gp.GRB.MAXIMIZE,
        obj=np.concatenate((np.zeros(n), weights)), ub=np.concatenate((potentials, np.ones(n))),
        constr_csc=(coefficients, indices, pointers), rhs=np.append(potentials, float(utilization)*n),
        sense=np.full(n+1, b"="), qobj_coo=(-weights, (price_cols, price_cols)),
    ) as model:
        model.Params.Threads = 1
        model.Params.TimeLimit = max(.01, limit)
        model.Params.SoftMemLimit = 3.0
        model.Params.Method = 2
        model.Params.BarConvTol = 1e-10
        model.optimize()
        if model.Status != gp.GRB.OPTIMAL:
            raise ValueError(f"Posted-price and demand QP returned {model.Status}")
        # The analytically optimal normalized price is shared, although each product
        # has its own quote and can be changed jointly with another feasible quote.
        fraction = 1 - float(utilization)*n / potentials.sum()
        exact_obj = weights.sum()*fraction*(1-fraction)
        if abs(model.ObjVal-exact_obj) > 2e-8*max(1,abs(exact_obj)):
            raise ValueError("Revenue disagrees with the independent strict-concavity certificate")
        return dict(variables=model.NumVars, linear_constraints=model.NumConstrs,
                    quadratic_objective_nonzeros=model.NumQNZs, nonzeros=model.NumNZs,
                    native_status="OPTIMAL", native_runtime=str(model.Runtime),
                    normalized_revenue=str(model.ObjVal))


def check_nominal_prices(submitted, group_rates, group_rows, ceiling):
    """Check the original price-demand law for each product using rational arithmetic."""
    from fractions import Fraction
    if not isinstance(submitted, list) or len(submitted) != len(group_rows):
        raise ValueError("Missing posted prices")
    for spec, rates, (n,a,b,total,weights,base) in zip(submitted, group_rates, group_rows, strict=True):
        if type(spec.get("goods")) is not int or spec["goods"] != n:
            raise ValueError("Incorrect catalogue group length")
        if rates["format"] == "affine_rational":
            first,step = Fraction(rates["first"]),Fraction(rates["increment"])
        if spec.get("format") == "common_quote":
            quote = Fraction(spec["value"])
            if not 0 <= quote <= ceiling:
                raise ValueError("Quote outside the price domain")
            scale = 2*base*(1-quote/ceiling)/total
            if rates["format"]=="affine_rational":
                if (first,step)!=(scale*a,scale*b):
                    raise ValueError("Posted quote disagrees with product demand")
                continue
            denom = rates["denominator"]
            if any(z*scale.denominator != denom*scale.numerator*(a+j*b) for j,z in enumerate(rates["numerators"])):
                raise ValueError("Posted quote disagrees with itemized demand")
        elif spec.get("format") == "common_denominator":
            prices,den = spec["numerators"],spec["denominator"]
            if type(den) is not int or den<=0 or len(prices)!=n:
                raise ValueError("Invalid itemized prices")
            # KKT was validated for these same rates. Their ratio to their
            # individual demand intercepts is constant within each group.
            rate0 = first if rates["format"]=="affine_rational" else Fraction(rates["numerators"][0],rates["denominator"])
            expected = ceiling*(1-rate0*total/(2*base*a))
            if any(type(z) is not int or z*expected.denominator!=den*expected.numerator for z in prices):
                raise ValueError("An itemized price violates its price-demand equation")
        else:
            raise ValueError("Unrecognized price representation")
