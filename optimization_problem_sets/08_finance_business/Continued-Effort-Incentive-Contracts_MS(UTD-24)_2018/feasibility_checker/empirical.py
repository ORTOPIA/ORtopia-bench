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


def reserve_contract(x,z,with_setup):
    """A continuous promise until exit. A jump credits exactly beta.
    Terminal upper regime pays any excess and applies permanent commission.
    Lower exit occurs continuously, pays nothing, and returns to baseline.
    Cash, jobs and switching never depend on the unobserved effort process.
    """
    from decimal import Decimal,localcontext
    from fractions import Fraction
    def val(k):return Fraction(str(x[k]))
    m,r,rho=val('mu'),val('r'),val('rho')
    if with_setup:
        m0,b,c,K,R,cap=map(val,['base_rate','effort_cost','work_cost','start_cost','event_reward','W_cap'])
    else:
        m0,b,R=map(val,['mu_low','c','R']);c=b;K=0
    assert m>m0>0 and r==rho and r>0 and c>=b>0 and R*(m-m0)>c
    B=b/(m-m0)
    D=m*B if with_setup else m*B-b
    top=D/r
    if with_setup:assert K>0 and 0<top<cap
    assert Fraction(z['jump_rational'])==B
    assert Fraction(z['commission_promise_rational'])==top
    assert Fraction(z['setup_rational'])==K
    # Optional fixed public work/pause cycles (only the setup problem).
    if with_setup and z['family'] in ('calendar_restart_v1','random_restart_v1'):
        assert set(z)=={'family','active_days','pause_days','jump_rational','commission_promise_rational','setup_rational','principal_profit','promise_start'}
        on=z['active_days'];off=z['pause_days']
        assert type(on) is int and type(off) is int and min(on,off)>0
        # First period starts active, immediate expense K and one restart
        # after every pause. Flow b while active, zero otherwise. Commission
        # B per active event only. Promise continuous through every switch.
        cyc=-math.expm1(-float(r)*(on+off))
        prop=-math.expm1(-float(r)*on)/cyc
        if z['family']=='random_restart_v1':
            # Predictable Poisson switching intensity is the reciprocal
            # mean duration in the pre-switch state. Condition (1) follows
            # from q bounded by 1. Active start, discounted setup count
            # 1/cyc. The suspended promise equals b/(r+b) times W.
            a=Fraction(1,on);idle=Fraction(1,off)
            cyc=float(1-(a/(r+a))*(idle/(r+idle)))
            prop=float((r+idle)/(r+a+idle))
            active=top*(r+idle)/(r+a+idle);pause=active*idle/(r+idle)
            assert 0<=pause<=active<cap
            assert r*active==m*B+a*(pause-active)
            assert r*pause==idle*(active-pause)
        W=float(top)*prop
        assert 0<W<=cap and abs(z['promise_start']-W)<=1e-7
        j=float(m0*R/r)+float(((m-m0)*R-c-m*B)/r)*prop-float(K)/cyc
        assert abs(z['principal_profit']-j)<=1e-7
        return j
    assert set(z)=={'family','jump_rational','commission_promise_rational','setup_rational','initial_promise','principal_profit','payoff_upper'}
    y=Fraction(str(z['initial_promise']))
    assert 0<y<top
    # W decreases at D between arrivals, adds B at an event. Extra flow
    # rho W in addition to mandatory reimbursement where applicable.
    # (m-m0) B = b gives IC exactly even off path. No independent switches.
    with localcontext() as ctx:
        ctx.prec=60
        def dec(v):return Decimal(v.numerator)/v.denominator
        dd,mm,bb,rr,yy,tt=map(dec,[D,m,B,r,y,top])
        def psi(u):return dd*u+mm*((-bb*u).exp()-1)-rr
        a=Decimal(0);h=(mm+rr+1)/dd
        assert psi(a)<0<psi(h)
        for _ in range(150):
            mid=(a+h)/2
            if psi(mid)>0:h=mid
            else:a=mid
        # exp(-rt-kW) is a bounded stopped martingale. Exit below pays
        # unit transform; above has pre-commission score at least top.
        assert psi(a)<=0<=psi(h) and h-a<Decimal('1e-38')
        F_hi=(-a*yy).exp()
        F_lo=max(Decimal(0),(-h*yy).exp()-(-a*tt).exp())
        S=dec((m*R-c)/r);v=dec(m0*R/r)
        low=S-yy-dec(K)-(S-v)*F_hi
        high=S-yy-dec(K)-(S-v)*F_lo
        assert low<=high and high-low<Decimal('1e-7')
        assert abs(float(low)-z['principal_profit'])<=1e-7
        assert abs(float(high)-z['payoff_upper'])<=1e-7
        return float(low)

def evaluate(case, sol):
    if sol.get("family")=="continuous_score_v1":return reserve_contract(case,sol,False)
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
