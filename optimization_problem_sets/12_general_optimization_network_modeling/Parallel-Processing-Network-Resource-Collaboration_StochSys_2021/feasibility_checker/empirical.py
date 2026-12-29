"""Independent primal checks for the registered empirical instance."""
import json
import math

def alternating_cost(x,z):
    # A cycle starts with an empty system and consists of the time to
    # the first arrival and the ensuing busy period. Its duration can
    # correlate with the cost within the cycle. The next cycle is fresh.
    assert set(z)=={'rule','discipline','order','homogeneous_costs','cycle_discount','infinite_horizon_expected_discounted_cost'}
    assert x['initial']==[0,0] and x['r']==1 and x['incidence_matrix']==[[1,1]]
    assert len(z['order'])==2 and len(z['homogeneous_costs'])==2
    assert sorted(z['order'])==['NE','PS']
    values=[]
    for i in range(2):
        priority=[z['order'][i],z['order'][1-i]]
        submitted=dict(priority=priority,discipline=z['discipline'],infinite_horizon_expected_discounted_cost=z['homogeneous_costs'][i])
        values.append(evaluate(x,submitted))
    mu=x['mu_per_minute'][0];lam=x['actual_load']*mu;discount=x['discount_per_min']
    assert min(mu,lam,discount)>0
    cycle=z['cycle_discount']
    idle=lam/(lam+discount)
    busy=cycle/idle
    assert 0<busy<1 and 0<cycle<1
    # First-step conditioning: B(d)=(mu+lambda*B(d)^2)/(mu+lambda+d).
    assert abs(busy*(mu+lam+discount)-mu-lam*busy*busy)<1e-12
    # Let V0,V1 be constant-priority values. One cycle earns expected
    # discounted cost (1-C)Vi. Alternate by solving the two renewal rows.
    alt=(values[0]+cycle*values[1])/(1+cycle)
    assert abs(alt-z['infinite_horizon_expected_discounted_cost'])<=1e-8
    return alt


def evaluate(c, s):
    if s.get("rule")=="alternate_after_every_busy_period":return alternating_cost(c,s)
    if s["discipline"] != "work-conserving preemptive resume, FIFO within class":
        raise NotImplementedError("Supply a preemptive-resume priority policy")
    tally = c["observed"]["calls"]
    mu = c["mu_per_minute"][0]
    assert mu > 0 and all(math.isclose(u,mu) for u in c["mu_per_minute"])
    assert sorted(s["priority"]) == sorted(tally)
    lam = c["actual_load"]*mu
    delta = c["discount_per_min"]
    # Uniformization with a geometric upper bound on omitted rewards.
    def queue_cost(arr):
        rate=arr+mu;f=rate/(delta+rate);p=arr/rate;mass=[1.];value=0.
        for k in range(1000):
            value+=f**k*sum(i*x for i,x in enumerate(mass))/(rate+delta)
            nxt=[0.]*(len(mass)+1)
            for i,x in enumerate(mass):nxt[i+1]+=p*x;nxt[max(i-1,0)]+=(1-p)*x
            mass=nxt
        return value,f**1000*(1000/(1-f)+f/(1-f)**2)/(rate+delta)
    a, ea = queue_cost(lam)
    b, eb = queue_cost(lam*tally[s["priority"][0]]/sum(tally.values()))
    costs = dict(zip(("PS","NE"), c["holding_cost"], strict=True))
    value = b*costs[s["priority"][0]] + (a-b)*costs[s["priority"][1]]
    error = 2*ea+eb
    assert abs(value-s["infinite_horizon_expected_discounted_cost"]) <= error+1e-8, "Priority policy cost mismatch"
    return value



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
        if decisions.get("kind") == "marked_fifo":
            if set(packet) - {"decisions", "instance_id", "instance_sha256", "problem_id", "schema_version"}:
                raise ValueError("Submit the policy only, without a claimed objective")
            from empirical_marked import policy_upper
            upper = policy_upper(instance, decisions)
            return {"passed": True, "category": "verified", "feasibility_passed": True,
                    "optimality_checked": False, "objective_kind": "policy_cost_upper_bound",
                    "verified_objective_interval": [None, upper]}
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except ImportError as exc:
        return {"passed": None, "category": "check_error", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
