"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        if isinstance(decisions, dict) and decisions.get('policy') == 'time_remaining_and_inventory':
            _verify_policy = _certificate_checker()
            from fractions import Fraction
            from decimal import localcontext
            with localcontext() as context:
                context.prec = 72
                lb, ub, _ = _verify_policy(model, decisions)
            lb, ub = Fraction(lb), Fraction(ub)
            assert lb <= ub
            return dict(passed=True, category="verified", feasibility_passed=True,
                        optimality_checked=False, objective_verified=False,
                        objective_kind="policy_guarantee", objective_sense="max",
                        verified_objective_interval=[str(lb), str(ub)])
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


def original(case, sol):
    """Charge one constant price at positive inventory and stop at stockout."""
    if set(sol) - {'positive_stock_price_USD', 'policy', 'policy_value_USD', 'status', 'candidate_prices', 'search_seconds', 'full_policy_upper_USD'}:
        raise NotImplementedError('Use one scalar positive_stock_price_USD')
    p = sol['positive_stock_price_USD']
    assert type(p) in (int, float) and p >= 0 and math.isfinite(p)
    seq = case['evidence']['daily_entries']
    rate = sum(seq) / len(seq)
    m = case['evidence']['displayed_USD']
    assert case['WTP_uniform_max'] == 2 * m and case['Lambda'] == rate and (0 <= p <= 2 * m)
    assert min(rate / 2 - case['capacity'] / case['T'], *[rate / 2 - g / t for g, t in zip(case['sales_targets'], case['checkpoints'])], *[rate * m / 2 - g / t for g, t in zip(case['revenue_targets'], case['checkpoints'])]) > 0

    def survival(n, t):
        x = t * rate * (1 - p / (2 * m))
        return 1 - math.exp(-x) * sum((x ** k / math.factorial(k) for k in range(n)))
    C = case['capacity']
    v = p * sum((survival(k, case['T']) for k in range(1, C + 1)))
    for t, g, h in zip(case['checkpoints'], case['sales_targets'], case['revenue_targets']):
        for k in range(C + 1):
            mass = (1 if k == 0 else survival(k, t)) - (survival(k + 1, t) if k < C else 0)
            v -= mass * (case['sales_penalty'] * max(0, g - k) + case['revenue_penalty'] * max(0, h - k * p))
    if 'policy_value_USD' in sol:
        assert abs(v - sol['policy_value_USD']) < 1e-05
    return v

def feedback(case,sol):
    assert set(sol)=={'opening','after_checkpoint','net_value'}
    assert len(case['checkpoints'])==2 and case['checkpoints'][-1]==case['T']
    original(case,{'positive_stock_price_USD':case['evidence']['displayed_USD']})
    C=case['capacity'];T=case['T'];t=case['checkpoints'][0];high=case['WTP_uniform_max']
    assert type(C)==int and C>0 and 0<t<T and len(case['sales_targets'])==len(case['revenue_targets'])==2
    assert min(case['sales_penalty'],case['revenue_penalty'])>0
    for k in ('sales_targets','revenue_targets'):
        assert 0<=case[k][0]<=case[k][1]
    assert case['sales_targets'][-1]<=C
    p=sol['opening'];q=sol['after_checkpoint']
    assert type(q)==list and len(q)==C
    for a in [p]+q:assert type(a) in (int,float) and math.isfinite(a) and a>=0
    def probs(price,dt,n):
        theta=dt*case['Lambda']*max(0,1-price/high)
        v=[math.exp(-theta)]
        for k in range(1,n):v.append(v[-1]*theta/k)
        v.append(max(0,1-sum(v)))
        assert math.isclose(sum(v),1,abs_tol=1e-12)
        return v
    def gaps(i,k,dollars):
        return (max(0,case['sales_targets'][i]-k)*case['sales_penalty'],max(0,case['revenue_targets'][i]-dollars)*case['revenue_penalty'])
    net=rev=first=late=total=0.;pen=[0.]*4
    for k,u in enumerate(probs(p,t,C)):
        a,b=gaps(0,k,p*k);pen[0]+=u*a;pen[1]+=u*b
        if a>0 or b>0:first+=u
        second=probs(q[k],T-t,C-k) if k<C else [1.]
        for j,v in enumerate(second):
            r=p*k+(q[k]*j if k<C else 0)
            c,d=gaps(1,k+j,r)
            assert 0<=k+j<=C
            prob=u*v
            rev+=prob*r;pen[2]+=prob*c;pen[3]+=prob*d
            if c>0 or d>0:late+=prob
            if k+j==C:total+=prob
            net+=prob*(r-a-b-c-d)
    return net,dict(revenue=rev,penalties=pen,first_gap=first,last_gap=late,stockout=total)

def evaluate(case,sol):
    if 'opening' not in sol:return original(case,sol)
    value,stats=feedback(case,sol)
    assert abs(value-sol['net_value'])<=1e-5
    return value


def _certificate_checker():
    """Certified posterior-free dynamic pricing with two sales/revenue checkpoints."""
    from fractions import Fraction as F
    import math
    def generate(x):
        return _verify_policy(x,None)[2]['witness']
    def _verify_policy(x,policy):
        U=int(x['WTP_uniform_max']);C=x['capacity'];T0=x['T']
        lam=F(str(x['Lambda']));p1=F(str(x['sales_penalty']));p2=F(str(x['revenue_penalty']))
        assert U==x['WTP_uniform_max']>0 and C==29 and T0==7 and x['checkpoints']==[4,T0]
        assert min(lam,p1,p2)>0 and all(min(x[k])>0 for k in ('sales_targets','revenue_targets'))
        N=256;money=100;P=10**11
        if policy is not None:
            assert set(policy)=={'policy','substeps_per_day','prices_cents'}
            assert policy['policy']=='time_remaining_and_inventory' and policy['substeps_per_day']==N
            tab=policy['prices_cents']
            assert len(tab)==N*T0 and all(len(row)==C for row in tab)
        else:tab=[]
        Def=4*U*lam.denominator*P*N
        def H(v):return lam.numerator*max(0,U*P+v)**2
        Fden=U*money*lam.denominator*N
        lo=[0]*(C+1);hi=lo.copy()
        for i,k in enumerate(reversed(range(2))):
            sales=x['sales_targets'][k]
            for j in range(C+1):
                pen=p1*max(sales-C+j,0)
                lo[j]-=math.ceil(P*pen)
                hi[j]-=math.floor(P*pen)
            for it in range(N*(x['checkpoints'][k]-(x['checkpoints'][k-1]if k else 0))):
                a,b=lo,hi
                lo=[a[0]];hi=[b[0]]
                row=[]
                for j in range(1,C+1):
                    # Any nonnegative upper increment passing the endpoint inequalities suffices.
                    v=max(H(b[j-1]-b[j]),H(hi[j-1]-b[j]))
                    h=b[j]+(v+Def-1)//Def
                    for _ in range(4):
                        v=max(H(b[j-1]-b[j]),H(hi[j-1]-h))
                        h=b[j]+(v+Def-1)//Def
                    assert (h-b[j])*Def>=max(H(b[j-1]-b[j]),H(hi[j-1]-h))
                    hi.append(h)
                    if policy is None:
                        price=min(money*U,max(0,round(F(money*(P*U-b[j-1]+b[j]),2*P))))
                    else:price=tab[it+i*(T0-x['checkpoints'][0])*N][j-1]
                    assert type(price)==int and 0<=price<=money*U
                    row.append(price)
                    raw=price*(P//money)
                    rate=lam.numerator*(U*money-price)
                    h=a[j]+min(rate*(raw+a[j-1]-a[j])//Fden, rate*(raw+lo[j-1]-a[j])//(Fden+rate))
                    assert (h-a[j])*Fden<=min(rate*(raw+a[j-1]-a[j]),rate*(raw+lo[j-1]-h))
                    lo.append(h)
                    assert h<=hi[j]
                if policy is None:tab.append(row)
        gross=F(lo[C],P)
        penalty=p2*sum(F(str(y))for y in x['revenue_targets'])
        v=dict(days=T0,states_per_substep=C,linear_intervals=T0*N,endpoint_inequalities=4*N*T0*C,sales_net_lower=str(gross),maximum_total_revenue_penalty=str(penalty),revenue_checkpoint_count=2,sales_checkpoint_count=2)
        if policy is None:v.update(witness=dict(policy='time_remaining_and_inventory',substeps_per_day=N,prices_cents=tab))
        return gross-penalty,F(hi[C],P),v
    return _verify_policy
