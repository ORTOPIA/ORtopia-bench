"""Independent primal checks for the registered empirical instance."""
import json
import math

def constant_evaluate(c, s):
    w = s["wage"]
    assert 0 <= w <= c["cM"], "Wage outside the contract domain"
    if s["effort"] != 0:
        raise NotImplementedError("This contract form uses constant wages and zero effort")
    assert c["g_high"] > 0 and c["r"] > 0
    assert len(s["agent_utilities"]) == 2
    for theta,u in zip([c["theta_b"],c["theta_g"]], s["agent_utilities"]):
        assert math.isclose(theta*math.sqrt(w),u) and theta*math.sqrt(w) >= c["R"], "Participation violated"
    assert math.isclose(c["p_b"]+c["p_g"],1) and s["normalized_profit"] == -w
    return -w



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
        if isinstance(decisions, dict) and decisions.get('form') == 'stopped_output_promises':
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
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}

def threshold_value(c,theta,offer):
    # Observable first-passage contract. No type, effort or future information used for payments.
    assert set(offer)=={'before','after','threshold'}
    lo,hi,L=[offer[k]for k in ('before','after','threshold')]
    assert all(type(v)in (int,float)and math.isfinite(v)for v in (lo,hi,L))
    assert 0<=lo<hi<=c['cM'] and L>0
    a,r,s,G=c['aM'],c['r'],c['sigma'],c['g_high']
    assert min(a,r,s,G,theta)>0
    k=math.sqrt(2*r)/s
    p=2*r/(a+math.sqrt(a*a+2*r*s*s))
    m=(-a-math.sqrt(a*a+2*r*s*s))/s**2
    q=r*G/(a*k)
    A=(k*q-m*(q+G))/(p-m)
    B=(p*(q+G)-k*q)/(p-m)
    assert A>0 and B>0 and p>0>m
    # u is the utility net of theta sqrt(lo). d is current output relative to
    # the endogenous effort switch. Left tail is bounded at minus infinity.
    def u(d):
        if d<=0:return q*math.exp(k*d)
        return A*math.exp(p*d)+B*math.exp(m*d)-G
    assert math.isclose(A+B-G,q,rel_tol=1e-10)
    assert math.isclose(p*A+m*B,k*q,rel_tol=1e-10)
    assert math.isclose(k*q*a,r*G,rel_tol=1e-10)
    # u'(0)=rG/a, and u''>0 everywhere because A,B,q>0.
    # The HJB therefore maximizes over BOTH actions at every output,
    # including for a mimicking type who optimally chooses her own effort.
    target=theta*(math.sqrt(hi)-math.sqrt(lo))
    if target<=q:raise NotImplementedError('Threshold below active-effort region')
    left=0.;right=math.log((target+G)/A)/p
    assert right>0
    for _ in range(90):
        d=(left+right)/2
        if u(d)<target:left=d
        else:right=d
    D=(left+right)/2
    assert math.isclose(u(D),target,rel_tol=1e-11,abs_tol=1e-12)
    d=D-L
    # Principal's normalized value below first passage: -lo+z(d).
    # z solves r z = r income + a z' + sigma^2 z''/2 in high effort
    # and r z = sigma^2 z''/2 at low effort, with continuous slope.
    def linear(income,terminal):
        a1=math.exp(p*D)
        a2=math.exp(m*D)
        f=(terminal-income-a2*k*income/(m-k))/(a1-a2*(p-k)/(m-k))
        g=(k*income-(p-k)*f)/(m-k)
        h=income+f+g
        assert math.isclose(p*f+m*g,k*h,abs_tol=1e-10)
        assert math.isclose(income+f*a1+g*a2,terminal,abs_tol=1e-10)
        if d<=0:return h*math.exp(k*d)
        return income+f*math.exp(p*d)+g*math.exp(m*d)
    effort=linear(1.,0.)
    laplace=linear(0.,1.)
    assert 0<=effort<=1 and 0<=laplace<=1
    profit=-lo+linear(a,lo-hi)
    assert math.isclose(profit,a*effort-lo-(hi-lo)*laplace,abs_tol=1e-10)
    U=theta*math.sqrt(lo)+u(d)
    assert math.isclose(U,theta*(math.sqrt(lo)+(math.sqrt(hi)-math.sqrt(lo))*laplace)-G*effort,abs_tol=1e-10)
    return dict(utility=U,profit=profit,effort_fraction=effort,discounted_hitting=laplace,switch_output=-d)

def both(c,s):
    assert set(s)=={'form','chosen','bad_constant','good_screen','good_only'}
    assert s['form']=='observable_first_passage' and s['chosen'] in ('two_hire','exclusion')
    tb,tg,R=c['theta_b'],c['theta_g'],c['R']
    assert 0<tb<tg and R>0 and c['utility']=='sqrt(c)'
    assert min(c['p_b'],c['p_g'])>0 and math.isclose(c['p_b']+c['p_g'],1.)
    w=s['bad_constant']
    assert type(w)in (int,float)and 0<=w<=c['cM']
    wb,wgc=tb*math.sqrt(w),tg*math.sqrt(w)
    # The constant offer always induces zero effort, even for a mimicker.
    bg,gg=[threshold_value(c,t,s['good_screen']) for t in [tb,tg]]
    bd,gd=[threshold_value(c,t,s['good_only']) for t in [tb,tg]]
    assert wb>=R and gg['utility']>=R
    assert wb>=bg['utility'] and gg['utility']>=wgc
    assert bd['utility']<=R<=gd['utility']
    return dict(two_hire=c['p_g']*gg['profit']-c['p_b']*w,
                exclusion=gd['profit'],bad_on_good=bg,good_on_good=gg,
                bad_on_only=bd,good_on_only=gd,
                bad_truth=wb,good_on_bad=wgc,screen_IC=[wb-bg['utility'],gg['utility']-wgc],
                exclusion_slacks=[R-bd['utility'],gd['utility']-R])

def evaluate(c,s):
    if s.get('form')!='observable_first_passage':
        return constant_evaluate(c,s)
    return both(c,s)[s['chosen']]


def _certificate_checker():
    """Cap-safe output-adapted contract under screening or exclusion (original P0510)."""
    from fractions import Fraction as F
    import math
    def data(x):
        return [F(str(x[k]))for k in ('R','r','sigma','aM','g_high','theta_b','theta_g','p_b','p_g','cM')]
    def build(x):
        R,r,s,a,G,b,g,p,q,C=data(x)
        return dict(form='stopped_output_promises',regime='exclusion',start=str(R+F(1,10**10)),jump=str(G/a+F(1,10**10)),radius='1/25',
                    wage_before='((W+G)/theta_g)^2',wage_after='(W_stop/theta_g)^2',
                    good_effort='aM before stopping, zero forever after stopping',
                    promise='W(t)=start+r*jump*(Y(t)-aM*t), stopped at first |W(t)-start|>=radius')
    def _verify_policy(x,z):
        R,r,s,a,G,b,g,p,q,C=data(x)
        assert x['utility']=='sqrt(c)' and min(r,s,a,G,b,p,q,C)>0 and g>b and p+q==1
        assert set(z)=={'form','regime','start','jump','radius','wage_before','wage_after','good_effort','promise'}
        assert z['form']=='stopped_output_promises' and z['regime']=='exclusion'
        assert z['wage_before']=='((W+G)/theta_g)^2' and z['wage_after']=='(W_stop/theta_g)^2'
        assert z['good_effort']=='aM before stopping, zero forever after stopping'
        assert z['promise']=='W(t)=start+r*jump*(Y(t)-aM*t), stopped at first |W(t)-start|>=radius'
        z0,H,d=map(F,(z['start'],z['jump'],z['radius']))
        assert z0>R and b*z0/g<R and z0>d>0 and a*H>G
        cap=((z0+d+G)/g)**2
        assert cap<C
        # Profit relaxation from the original model, separately for both private types.
        def full(t):
            assert (R+G)**2<t*t*C and a>2*G*(R+G)/t**2
            return a-((R+G)/t)**2
        good=full(g);bad=full(b)
        screen=p*bad+q*good
        ub=max(good,screen)
        # Under the recommended action, W stopped is a bounded martingale with variance
        # at most vol^2 t. The killed exponential-time probability is sech(d sqrt(2r)/vol).
        vol=r*H*s
        arg2=2*r*d*d/(vol*vol)
        tail=1/sum(arg2**n/math.factorial(2*n)for n in range(9))
        wage=((z0+G)**2+vol**2/r)/g**2
        lb=a*(1-tail)-wage
        assert lb>screen and lb<good<0
        return lb,ub,dict(global_upper=str(ub),screen_upper=str(screen),exclusion_lower=str(lb),exclusion_upper=str(good),
            regime_proved='exclusion',max_wage=str(cap),wage_cap=str(C),strict_IC_flow=str(a*H-G),participation_slack=str(z0-R),
            bad_response_below_reservation=str(R-b*z0/g),discounted_exit_upper=str(tail),pooling_control_wage=str((R/b)**2),
            signed_gap='(upper-lower)/min(abs(upper),abs(lower))',variance_bound=str(vol**2/r))
    return _verify_policy
