"""Independent primal checks for the registered empirical instance."""
import json
import math

def mixed_exit(x,z):
    # No instant payment; upon a failure a public Bernoulli draw ends the
    # contract with probability q. Otherwise move to full repair service.
    # A successful repair always restores maintenance. Fixed promises.
    assert set(z)=={'family','failure_exit_probability','U','D','pay_up','pay_down','principal_profit'}
    assert x['initial']=='up'
    q=z['failure_exit_probability'];U=z['U'];D=z['D']
    u,d,r=x['up_to_down_effort'],x['down_to_up_effort'],x['r']
    us,ds=x['up_to_down_shirk'],x['down_to_up_shirk']
    cu,cd=x['c_up'],x['c_down'];up,dn=z['pay_up'],z['pay_down']
    assert 0<q<=1 and min(U,D,up,dn)>=0
    Ju=(1-q)*D-U;Jd=U-D
    assert (u-us)*Ju>=cu-1e-12 and (d-ds)*Jd>=cd-1e-12
    assert abs(up+u*Ju-r*U)<1e-11 and abs(dn+d*Jd-r*D)<1e-11
    vd=x['R']*ds/(r*(r+us+ds))
    jd=(d*z['principal_profit']-cd-dn)/(r+d)
    ju=(x['R']-cu-up+u*((1-q)*jd+q*vd))/(r+u)
    assert abs(ju-z['principal_profit'])<=1e-9
    return ju


def check_reserve(x,z):
    # A complete parameterization of one observable, deterministic-stopping
    # contract. A single coefficient B is used for both jump directions.
    # In up W=B(1+y), in down W=By. y'=u in up, y'=-d in down, y continuous.
    # The payment beyond reimbursement is r W. Stop at first down-state y=0.
    assert set(z)=={'family','jump','reserve','profit_up','profit_down','principal_profit'}
    u=1/x['MTBF_hours'];d=1/x['MTTR_hours'];r=x['r'];b=z['jump'];y=z['reserve']
    us=x['up_to_down_shirk'];ds=x['down_to_up_shirk']
    cu=x['c_up'];cd=x['c_down'];R=x['R']
    assert min(u,d,r,cu,cd,R,ds)>0 and us>u and d>ds
    assert x['up_to_down_effort']==u and x['down_to_up_effort']==d
    assert math.isfinite(b) and math.isfinite(y) and y>=0 and b>0
    assert b*(us-u)>=cu and b*(d-ds)>=cd
    # On every active interval PK has drift r W - intensity*H - extra
    # = +u B or -d B and jumps H=-B,+B. IR holds up to deterministic exit.
    # Joint welfare if active forever, then subtract lost welfare at exit.
    def pair(a,m,pu,pd):
        return (((r+m)*pu+a*pd)/(r*(r+a+m)),(m*pu+(r+a)*pd)/(r*(r+a+m)))
    su,sd=pair(u,d,R-cu,-cd)
    vu,vd=pair(us,ds,R,0.)
    # Discounted probability of hitting zero in repair. Bounded solution
    # of u f_u' + u(f_d-f_u)=r f_u, -d f_d' + d(f_u-f_d)=r f_d,
    # f_d(0)=1. Discount kills residual at infinity.
    p=r/u;q=r/d
    k=(math.sqrt((p+q)**2+4*(p+q))-p+q)/2
    A=1/(1+p+k)
    assert k>0 and 0<A<1 and abs(A-(1+q-k))<1e-12
    fd=math.exp(-k*y)
    ju=su-(sd-vd)*A*fd-b*(1+y)
    jd=sd-(sd-vd)*fd-b*y
    assert abs(ju-z['profit_up'])<=1e-7 and abs(jd-z['profit_down'])<=1e-7
    assert x['initial'] in ('up','down')
    val=ju if x['initial']=='up' else jd
    assert abs(z['principal_profit']-val)<=1e-7
    return val

def evaluate(c, s):
    if s.get("family")=="mixed_failure_v1":return mixed_exit(c,s)
    if s.get("family")=="reserve_with_repair_exit_v1":return check_reserve(c,s)
    u,d,r = 1/c["MTBF_hours"], 1/c["MTTR_hours"], c["r"]
    U,V = s["W_up"],s["W_down"]
    up,down = s["extra_up"],s["extra_down"]
    assert min(U,V,up,down) >= 0
    assert math.isclose(r*U,up+u*(V-U)) and math.isclose(r*V,down+d*(U-V)), "Promised utility mismatch"
    assert r*U+1e-11 >= up+c["c_up"]+c["up_to_down_shirk"]*(V-U)
    assert r*V+1e-11 >= down+c["c_down"]+c["down_to_up_shirk"]*(U-V)
    j = s["principal_profit"]
    jdown = (d*j-c["c_down"]-down)/(r+d)
    assert math.isclose(r*j,c["R"]-c["c_up"]-up+u*(jdown-j)), "Principal Bellman residual"
    return j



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
