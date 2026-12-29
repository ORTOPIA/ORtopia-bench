"""Independent primal checks for the registered empirical instance."""
import json
import math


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

def evaluate(c, s):
    if s.get("family") in ("continuous_score_v1","calendar_restart_v1","random_restart_v1"):return reserve_contract(c,s,True)
    mu,base,rho,r = c["mu"],c["base_rate"],c["rho"],c["r"]
    b,fee,W = c["effort_cost"],s["event_bonus"],s["promised_utility"]
    assert (mu-base)*fee >= b-1e-10, "Incentive condition violated"
    assert math.isclose(rho*W,s["flow"]+mu*fee-b) and 0 <= W <= c["W_cap"]
    assert s["flow"] >= b and fee >= 0 and s["initial_setup"] == c["start_cost"]
    value = (c["event_reward"]*mu-(c["work_cost"]-b)-s["flow"]-mu*fee)/r-c["start_cost"]
    assert math.isclose(value,s["principal_profit"])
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
