"""Independent primal checks for the registered empirical instance."""
import json
import math

from itertools import product
from fractions import Fraction as Q

def integrate(f,l,r,knots):
    terms=sorted({l,r}|{v for v in knots if l<v<r})
    return sum((y-x)*(f(x)+4*f((x+y)/2)+f(y))/6 for x,y in zip(terms,terms[1:]))


def evaluate(c, s):
    lo,mid,hi = map(Q,c["support"])
    bins = [(lo,mid),(mid,hi)]
    masses = []
    for store in c["stores"]:
        p = Q(store["lower_bin_probability"])
        masses.append((p,1-p))
    W = Q(c["warehouse_stock"])
    assert c["initial_on_hand"] == [0]*4
    b=Q(c['shortage_cost']);h=Q(c['holding_cost']);ship_cost=Q(c['shipping_cost'])
    assert c['periods']==2 and len(masses)==4 and 0<lo<mid<hi
    assert h>0 and b>0 and ship_cost>=0 and W>=0 and all(0<m[0]<1 for m in masses)
    w_end=Q(c['disposal_cost'])
    refined='censor_cut' in s['policy']
    cutoff=Q(s['policy']['censor_cut']) if refined else lo
    patterns=3**4 if refined else 16
    shares=s['policy'].get('day2_share_by_mask',['1']*patterns)
    assert type(shares)==list and len(shares)==patterns and all(0<=Q(k)<=1 for k in shares)
    def charge(i,x):
        return sum(w/(r-l)*integrate(lambda d:b*max(0,d-x)+h*max(0,x-d),l,r,[x]) for (l,r),w in zip(bins,masses[i]))

    assert 0 <= Q(s["policy"]["day1_share"]) <= 1
    assert type(s["policy"]["stockout_weight"]) is int and s["policy"]["stockout_weight"] > 0
    fraction=Q(s['policy']['day1_share']); weight=s['policy']['stockout_weight']
    first=W*fraction/4
    assert not refined or lo<cutoff<first
    val=sum(charge(i,first) for i in range(4))+(ship_cost-w_end)*4*first+w_end*W
    mass=Q(0)
    for index,mask in enumerate(product([0,1,2] if refined else [0,1],repeat=4)):
        priorities=[weight if flag==1 else 1 for flag in mask]
        orders=[Q(shares[index])*(W-4*first)*p/sum(priorities) for p in priorities]
        assert min(orders)>=0 and 4*first+sum(orders)+(1-Q(shares[index]))*(W-4*first)==W and 4*first+sum(orders)<=W
        probs=[];costs=[]
        for i,(flag,order) in enumerate(zip(mask,orders)):
            prob=cost=Q(0)
            for (l,r),w in zip(bins,masses[i]):
                start=max(first,l) if flag==1 else max(l,cutoff) if refined and flag==0 else l
                end=r if flag==1 else min(first,r,cutoff) if flag==2 else min(first,r)
                if end<=start:continue
                prob+=w*(end-start)/(r-l)
                cost+=w/(r-l)*integrate(lambda d:charge(i,order+max(0,first-d)),start,end,
                                         [first+order-y for y in (lo,mid,hi)])
            probs.append(prob); costs.append(cost)
        from math import prod
        mass+=prod(probs)
        val+=prod(probs)*(ship_cost-w_end)*sum(orders)
        val+=sum(costs[i]*prod(probs[:i]+probs[i+1:]) for i in range(4))

    assert mass == 1 and val == Q(s["exact_feasible_expected_cost"]), "Incorrect policy cost"
    return val



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        if isinstance(decisions, dict) and decisions.get('policy') == 'observed_stock_equal_shortfall':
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
                        objective_kind="policy_guarantee", objective_sense="min",
                        verified_objective_interval=[str(lb), str(ub)])
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


def _certificate_checker():
    """Independent exact rational oracle bound for P0514, original (P)."""
    from fractions import Fraction as F
    import math
    from itertools import combinations
    def primitives(x):
        a,m,c=map(F,x['support'])
        W,w,b,h,C=[F(x[k])for k in ('warehouse_stock','disposal_cost','shortage_cost','holding_cost','shipping_cost')]
        e=C-w
        p=[F(k['lower_bin_probability'])for k in x['stores']]
        rho=[t/(m-a)for t in p]
        means=[(t*(m+a)+(1-t)*(m+c))/2 for t in p]
        assert x['initial_on_hand']==[0]*4 and x['periods']==2 and len(p)==4
        assert 0<e<b and 0<h and 0<a<m<c and W>0 and all(0<t<1 for t in p)
        return a,m,c,W,w,b,h,e,p,rho,means
    def build(x):
        a,m,c,W,w,b,h,e,p,rho,means=primitives(x)
        targets=[a+(b-e)/(b+h)/r for r in rho]
        first=[min(m,y+F(1,12))for y in targets]
        return dict(policy='observed_stock_equal_shortfall',day1=[str(y)for y in first],day2_target=[str(y)for y in targets])
    def _verify_policy(x,z):
        a,m,c,W,w,b,h,e,p,rho,means=primitives(x)
        assert set(z)=={'policy','day1','day2_target'} and z['policy']=='observed_stock_equal_shortfall'
        y=list(map(F,z['day1']));t=list(map(F,z['day2_target']))
        assert len(t)==len(y)==4
        R=W-sum(y)
        L=sum(t)-R
        assert R>0 and 0<L<=min(t)-a
        # At end of period 1 observe I_i=(y_i-D_i)+ <= y_i-a <= t_i.
        # If deficit delta=(L-sum I)+ >0, t_i-I_i>=t_i-L+delta>=delta.
        assert all(a<=u<=m and a<=v<=m and u-a<=v for u,v in zip(y,t))
        for i in range(4):
            assert (h+b)*rho[i]*(t[i]-a)==b-e
        def H(i,u):
            return sum(r*(max(u-l,F(0))**2-max(u-v,F(0))**2)/2 for r,(l,v) in zip((rho[i],(1-p[i])/(c-m)),[(a,m),(m,c)]))
        def quant(i,alpha):
            return a+alpha/rho[i] if alpha<=p[i]else m+(c-m)*(alpha-p[i])/(1-p[i])
        def base_cost(U,V):
            return w*W+sum(2*b*means[i]+(e-b)*(U[i]+V[i])+(b+h-e)*H(i,U[i])+(b+h)*H(i,V[i]) for i in range(4))
        A=[quant(i,(b-e)/(h+b-e))for i in range(4)]
        B=[quant(i,(b-e)/(h+b))for i in range(4)]
        assert B==t
        lb=base_cost(A,B)
        relaxed=base_cost(y,t)
        # Evaluate E[(L-ΣI)^k_+] by conditioning on the stores with I>0 and integrating on boxes.
        def moment(k):
            value=F(0)
            for n in range(5):
                for J in combinations(range(4),n):
                    coeff=math.prod(rho[i] if i in J else 1-rho[i]*(y[i]-a) for i in range(4))
                    assert coeff>=0
                    val=F(0)
                    for j in range(n+1):
                        for Hs in combinations(J,j):
                            val+=(-1)**j*max(L-sum(y[i]-a for i in Hs),F(0))**(n+k)
                    value+=coeff*val*math.factorial(k)/math.factorial(k+n)
            return value
        m1=moment(1);m2=moment(2)
        assert 0<m1*m1<=m2<=L*m1
        # Actual second target after shortage equalization remains in the lower-density interval.
        assert all(a<=u-L/4 for u in t)
        gap=(h+b)*sum(rho)*m2/32
        ub=relaxed+gap
        return lb,ub,dict(order_unit='normalized item',cost_unit='equivalent item-hours',day1_sum=str(sum(y)),day2_warehouse=str(R),deficit_max=str(L),mean_deficit=str(m1),second_moment_deficit=str(m2),unconstrained_lower_targets=[str(k)for k in A],cost_without_deficit=str(relaxed),deficit_cost_exact=str(gap),policy_cost_exact=str(ub),adaptation='Day 2 ships t_i−I_i−max(0,L−sum I)/4 in each store. I is observed on hand before order.',policy_expected_cost=float(ub))
    return _verify_policy
