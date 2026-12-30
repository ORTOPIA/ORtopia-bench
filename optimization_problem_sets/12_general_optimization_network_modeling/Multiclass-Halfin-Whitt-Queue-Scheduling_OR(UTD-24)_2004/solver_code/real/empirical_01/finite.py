"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as R


def near(x,y):
    return math.isclose(float(x),float(y),rel_tol=1e-12,abs_tol=1e-12)


def evaluate(x, s):
    lam = list(map(R,x["arrival_rates"]))
    h = list(map(R,x["holding_costs"]))
    a = R(x["discount_per_minute"])

    mu = list(map(R,x["service_rates"]))
    g = list(map(R,x["abandonment_rates"]))
    pen = list(map(R,x["abandonment_penalty"]))
    assert type(s["cap"]) is int and type(s["scale"]) is int and s["scale"] > 0
    assert all(type(y) is int for y in s["first_class_in_service"])
    n=x['number_of_servers'];B=s['cap'];sc=s['scale'];assert n==8 and B>=n and s['states_order'].startswith('total population')
    c=[hh+gg*pp for hh,gg,pp in zip(h,g,pen)]
    def envelope(q):return sum(c[i]*(q[i]+lam[i]/a)/(a+min(mu[i],g[i])) for i in (0,1))+R(1,sc)
    def ix(q):k=sum(q);return k*(k+1)//2+q[0]
    def bound(q,upper):
        if sum(q)>B:return envelope(q) if upper else 0
        return R(s['upper_scaled' if upper else 'lower_scaled'][ix(q)],sc)
    assert len(s['lower_scaled'])==len(s['upper_scaled'])==len(s['first_class_in_service'])==(B+1)*(B+2)//2
    comparisons=0
    for k in range(B+1):
        for i in range(k+1):
            q=(i,k-i);low,up=bound(q,False),bound(q,True);assert low<=up<=envelope(q)
            act=s['first_class_in_service'][ix(q)];cap=min(n,k);assert max(0,cap-q[1])<=act<=min(i,cap)
            for first in range(max(0,cap-q[1]),min(i,cap)+1):
                alloc=(first,cap-first);cost=0;rates=[];neigh=[]
                for j in (0,1):
                    waiting=q[j]-alloc[j];cost+=c[j]*waiting
                    for sign,rate in ((1,lam[j]),(-1,mu[j]*alloc[j]+g[j]*waiting)):
                        if rate:
                            t=list(q);t[j]+=sign;assert min(t)>=0;rates.append(rate);neigh.append(tuple(t))
                def lhs(upper):
                    val=up if upper else low
                    return (a+sum(rates))*val-sum(w*bound(t,upper) for w,t in zip(rates,neigh))
                assert lhs(False)<=cost
                if first==act:assert lhs(True)>=cost
                comparisons+=1
    q=x['initial_population'];assert sum(q)<=B and [float(bound(q,u)) for u in (False,True)]==s['finite_optimum_interval']
    work=[l/m for l,m in zip(lam,mu)];z=[v/sum(work) for v in work];theta=(n-sum(work))/math.sqrt(n)
    assert z==list(map(R,s['z'])) and near(theta,s['theta'])
    for i in (0,1):
        boundval=float(c[i]/a)*(sum(math.sqrt(float(zz)) for zz in z)+2*max(0,-theta))/min(1,float(g[i]/mu[i]))
        assert near(boundval,s['diffusion_policy_upper_values'][i])
    assert s['diffusion_feasible_waiting_class_zero_based']==s['diffusion_policy_upper_values'].index(min(s['diffusion_policy_upper_values']))

    return float(bound(q,True))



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
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Finite-state service allocation and discounted cost interval. Returned value is the policy upper bound.",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "policy_upper_bound", "objective_verified": False}
