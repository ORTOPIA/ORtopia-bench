"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F

SCALE = 10**220


def require(test, why):
    if not test:
        raise ValueError(why)

def as_fraction(x):
    return F(str(x))

def floor(x):
    return x.numerator // x.denominator

def ceil(x):
    return -floor(-x)

def interval_step(bounds, a, b):
    # A positive affine map on integer-scaled interval endpoints.
    lo, hi = bounds
    return floor(a*lo + b*SCALE), ceil(a*hi + b*SCALE)

def discounted_values(mu, mu0, rho, r, gift, cost, stages):
    require(mu > mu0 > 0 and r == rho and r>0 and cost>0 and gift>0, "Input domain")
    bonus = cost / (mu - mu0)
    agent = (mu*bonus-cost)/rho
    fixed = mu*(gift-bonus)/r
    background = mu0*gift/r
    welfare_bound = max(mu*gift-cost, mu0*gift)/r
    money = floor(fixed*SCALE), ceil(fixed*SCALE)
    results = [(F(money[0],SCALE),F(money[1],SCALE),agent,None)]
    for i in range(1, stages+1):
        next_agent = agent - bonus
        # Solve for discount-to-timeout from no-success survival and the initial incentive equality.
        discounted_exposure = next_agent / (mu*agent - cost)
        to_deadline = 1 - (mu+rho)*discounted_exposure
        require(0 <= next_agent < agent and 0 < to_deadline <= 1, "Phase boundary")
        require(agent*mu-cost>0 and (mu-mu0)*(agent-next_agent)==cost,
                "Minimum incremental return to effort")
        require(next_agent == discounted_exposure*(mu*agent-cost), "Agent's expected utility")
        success_weight = mu*discounted_exposure
        money = interval_step(money, success_weight, success_weight*gift + to_deadline*background)
        agent = next_agent
        results.append((F(money[0],SCALE),F(money[1],SCALE),agent,to_deadline))
    return bonus, background, welfare_bound, results

def evaluate(case, sol):
    # Verify every phase of the chosen contract without searching the
    # alternatives or inferring a stage count from the instance.
    mu,mu0,rho,r,gift,cost = [as_fraction(case[k]) for k in ("mu","mu_low","rho","r","R","c")]
    k = sol["selected_stage_count"]
    require(type(k) is int and 0 <= k <= floor(mu0/rho), "Invalid contract stage count")
    beta,bg,bound,vals = discounted_values(mu,mu0,rho,r,gift,cost,k)
    lo,hi = map(as_fraction,sol["principal_value_interval"])
    require(lo <= vals[k][0] <= vals[k][1] <= hi <= bound, "Policy payoff outside certified interval")
    require(as_fraction(sol["commission_exact"]) == beta, "Commission incentive")
    require(as_fraction(sol["agent_value_exact"]) == vals[k][2] and vals[k][2] >= 0, "Participation")
    require(as_fraction(sol["outside_value_exact"]) == bg, "Outside value")
    if k > 0:
        cutoff = -math.log(float(vals[k][3]))/float(r+mu)
        require(math.isclose(sol["first_cutoff_approx_windows"], cutoff, rel_tol=1e-12), "First-phase timeout")
    return (vals[k][0]+vals[k][1])/2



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
    return {"passed": True, "category": "verified", "scope": "Contract incentives, phase boundaries and discounted payoff enclosure",
            "optimality_checked": False, "value": score}
