"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c, sol):
    # The instance fixes FCFS with return to the central depot. The
    # witness consists of cycle moments and the queue stability identity.
    histogram = {int(j):count for j,count in c["potholes_per_order_histogram"].items()}
    n = sum(histogram.values())
    lam = F(n,c["exposure_hours"])
    assert lam == F(c["arrivals_per_hour"])
    service = {x:F(c["hours_per_job_setup"])+x*F(c["hours_per_pothole"]) for x in histogram}
    s1 = sum(service[x]*count for x,count in histogram.items())/n
    s2 = sum(service[x]**2*count for x,count in histogram.items())/n
    geo = c["geometry"]
    factor = geo["sphere_radius_km"]/c["travel_km_per_hour"]
    width = factor*math.radians(geo["east"]-geo["west"])*math.cos(math.radians((geo["north"]+geo["south"])/2))
    height = factor*math.radians(geo["north"]-geo["south"])
    a,b=width/2,height/2;angle=math.atan(b/a)
    # Polar area, with radial ceiling a/secant denominator in each sector.
    def simpson(f,l,r):
        n=512;dx=(r-l)/n
        return dx/3*sum((1 if j in (0,n) else 4 if j%2 else 2)*f(l+j*dx) for j in range(n+1))
    def moment(j):
        return (simpson(lambda t:(a/math.cos(t))**(2+j),0,angle)+simpson(lambda t:(b/math.sin(t))**(2+j),angle,math.pi/2))/((2+j)*a*b)
    m,m2=moment(1),moment(2);B=2*m+float(s1);second=4*m2+4*m*float(s1)+float(s2)
    bound=m+float(s1);ub=bound+float(lam)*second/(2*(1-float(lam)*B))

    assert 0 < float(lam)*B < 1
    for key,value in [("cycle_load",float(lam)*B),("mean_service_hours",float(s1)),
                      ("second_service_moment_hours_squared",float(s2)),
                      ("midpoint_one_way_travel_mean_hours",m),
                      ("midpoint_one_way_travel_second_moment",m2),
                      ("FCFS_wait_before_dispatch_hours",ub-bound),("feasible_upper_bound_hours",ub)]:
        assert math.isclose(value,float(F(sol[key])),rel_tol=1e-9,abs_tol=1e-9), key
    return ub



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'III-03') != 'III-03':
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
    return {"passed": True, "category": "verified", "scope": "Moment certificate for the FCFS midpoint-return policy specified by the instance",
            "optimality_checked": False, "value": score,
            "feasibility_passed": True,
            "objective_kind": "policy_upper_bound", "objective_verified": False}
