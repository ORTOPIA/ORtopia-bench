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

    # Static load allocation and one-dimensional Brownian reflection.
    mu = list(map(R,x["service_rates"]))
    idx = [(server,cls) for cls,server in x["activities_class_server"]]
    assert idx == [(0,0),(0,1),(1,0)] and h == [1,1]
    scv = list(map(R,x["service_scv"]))
    assert list(map(R,x["arrival_scv"])) == [1,1]
    assert type(s["holding_class_zero_based"]) is int and s["holding_class_zero_based"] in (0,1)
    effort=list(map(R,s['static_efforts']));assert len(effort)==3 and min(effort)>0
    assert effort[0]+effort[1]==1 and effort[2]==1
    assert lam[0]==mu[0]*effort[0]+mu[2]*effort[2] and lam[1]==mu[1]*effort[1]
    M=list(map(R,s['M']));z=list(map(R,s['server_duals']))
    assert len(z)==len(M)==2 and sum(z)==1 and all(M[i]*rate==z[k] for (k,i),rate in zip(idx,mu)) and sum(u*v for u,v in zip(lam,M))==1
    Sigma=[lam[0],lam[1]]
    for j,(k,i) in enumerate(idx):Sigma[i]+=mu[j]*scv[j]*effort[j]
    sigma=sum(variance*y**2 for variance,y in zip(Sigma,M));k=min(1/y for y in M)
    assert Sigma==list(map(R,s['covariance_diagonal'])) and R(s['workload_variance'])==sigma and k==R(s['workload_cost_rate'])==1/M[s['holding_class_zero_based']]
    assert R(s['optimal_value_squared_exact'])==k*k*sigma/(2*a**3) and near(s['brownian_optimum']**2,R(s['optimal_value_squared_exact']))

    assert s["brownian_optimum"] >= 0
    return math.sqrt(k * k * sigma / (2 * a**3))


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
    return {"passed": True, "category": "verified", "scope": "Static effort allocation, workload dual and Brownian reflection cost only. The finite-system rule is not replayed.",
            "objective_scope": "brownian_reflection", "optimality_scope": "brownian_reflection",
            "optimality_checked": True, "verified_optimum": score, "value": score}
