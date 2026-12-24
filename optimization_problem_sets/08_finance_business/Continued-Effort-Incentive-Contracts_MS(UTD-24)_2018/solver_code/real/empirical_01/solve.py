"""Optimize over executable contracts with a finite incentive-testing ladder."""
import argparse
from decimal import Decimal as D, Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parent
LIMIT = 3600
P = 90
DOWN = Context(prec=P, rounding=ROUND_FLOOR)
UP = Context(prec=P, rounding=ROUND_CEILING)

def cv(x, ctx):
    return ctx.divide(D(x.numerator), D(x.denominator))

def advance(bound, ctx, alpha, reward, q, outside):
    paid = ctx.multiply(cv(alpha,ctx),ctx.add(cv(reward,ctx),bound))
    return ctx.add(paid,ctx.multiply(cv(q,ctx),cv(outside,ctx)))

def main():
    t0 = time.monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", type=Path, default=ROOT/"case.json")
    parser.add_argument("--output-dir", type=Path, default=ROOT)
    args = parser.parse_args()
    raw = args.case.read_bytes()
    case = json.loads(raw)
    mu, low, r, rho, c, R = [F(str(case[k])) for k in ("mu","mu_low","r","rho","c","R")]
    assert mu>low>0 and r==rho>0 and c>0
    beta = c/(mu-low)
    W_c = (mu*beta-c)/rho
    V_c = mu*(R-beta)/r
    outside = low*R/r
    assert V_c>0 and outside>0 and W_c>0 and R>beta
    upper = max(outside,(mu*R-c)/r)
    # At level j, success advances to level j-1 and timeout ends collaboration.
    # At level zero, each donation earns beta immediately and there is no timeout.
    intervals = [(cv(V_c,DOWN),cv(V_c,UP))]
    timeouts = []
    for j in range(1,math.ceil(W_c/beta)):
        if time.monotonic()-t0 >= LIMIT:
            raise TimeoutError("Per-instance time cap")
        H = W_c-(j-1)*beta
        A = (mu*H-c)/(rho+mu)
        q = 1-(H-beta)/A
        assert 0<q<1 and A>0 and H>=beta and A*(1-q)==H-beta
        alpha = mu*(1-q)/(r+mu)
        previous = intervals[-1]
        intervals.append((advance(previous[0],DOWN,alpha,R,q,outside),
                          advance(previous[1],UP,alpha,R,q,outside)))
        timeouts.append(-math.log(float(q))/float(r+mu))
    k = max(range(len(intervals)),key=lambda i: intervals[i][0])
    best = intervals[k]
    other = max(max(hi for i,(lo,hi) in enumerate(intervals) if i!=k), cv(outside,UP))
    if best[0] <= other or cv(upper,UP)<best[0]:
        raise ValueError("Finite menu optimum not separated, or invalid upper bound")
    answer = {"status":"feasible_with_global_upper_bound",
        "case_sha256":hashlib.sha256(raw).hexdigest(),"selected_stage_count":k,
        "principal_value_interval":[str(x) for x in best],
        "agent_value_exact":str(W_c-k*beta),"upper_bound_exact":str(upper),
        "perpetual_commission_value_exact":str(V_c),"outside_value_exact":str(outside),
        "commission_exact":str(beta),"commission_agent_value_exact":str(W_c),
        "candidate_ladders_including_perpetual":len(intervals),
        "largest_other_candidate_upper":str(other),"interval_decimal_precision":P,
        "optimality_scope":"Maximum in the enumerated finite ladder family plus immediate termination. Global upper bound uses joint surplus and participation. Global optimality over all admissible contracts is open.",
        "rule":"Start in level K. In level j>0, the elapsed clock resets to zero. If a donation occurs before the cutoff, pay zero and move to level j-1. Otherwise terminate with no transfer at the cutoff. At level zero pay beta on every donation forever. A tie at the cutoff terminates (probability zero). After termination the principal earns baseline donations.",
        "cutoff_formula":"H_j=W_c-(j-1)*beta; A_j=(mu*H_j-c)/(rho+mu); q_j=1-(H_j-beta)/A_j; T_j=-log(q_j)/(rho+mu) in model windows.",
        "ic_argument":"With s remaining before timeout, the full-effort continuation utility is w(s)=A_j(1-exp(-(rho+mu)*s)). It is nonnegative and increases in s. Thus it is largest at entry, where w(T_j)=H_j-beta; H_j-w(s)>=beta=c/(mu-mu_low) after every no-success history. At level zero, the beta payment meets IC with equality. These local inequalities integrate via the compensated counting-process identity for every predictable switching deviation. Bounded continuation values and discount imply a vanishing terminal remainder.",
        "upper_bound_argument":"With equal discounts, add agent and principal values to cancel transfers. Net expected flow while active is mu*R-c, and after termination it is mu_low*R. The time-discounted weighted sum is at most the greater flow divided by r; promised agent utility is nonnegative.",
        "first_cutoff_approx_windows":timeouts[k-1] if k else None}
    (args.output_dir/"solution.json").write_text(json.dumps(answer,indent=2)+"\n")
    elapsed = time.monotonic()-t0
    (args.output_dir/"solve_timing.json").write_text(json.dumps({"wall_seconds":elapsed,"wall_limit_seconds":LIMIT,"runs":1},indent=2)+"\n")
    print(k,best,upper,elapsed)

if __name__ == "__main__":
    main()
