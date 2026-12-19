import numpy as np

def maxabs(a):
    return float(np.max(np.abs(a)))

def maintenance(d):
    n=d["grid_or_stage_count"]
    r,up,ush,down,dsh,cu,cd,R=[d[k] for k in ("r","mu_up","mu_up_shirk","mu_down","mu_down_shirk","c_up","c_down","R")]
    bu,bd=cu/(ush-up),cd/(down-dsh)
    # Grid of observable events to go; phase 1 is the final active up period.
    up_phase=np.arange(1,n+1)%2==1
    rate=np.where(up_phase,up,down)
    beta=np.where(up_phase,-bu,bd)
    w=np.zeros(n+1)
    kd=down/(r+down)
    for i in range(1,n+1,2):
        w[i]=w[i-1]+bu
        if i<n:
            w[i+1]=max(down*bd/r,kd*w[i])
    h=np.where(up_phase,-bu,np.maximum(bd,w[:-1]-w[1:]))
    bonus=h+w[1:]-w[:-1]
    ell=r*w[1:]-rate*h
    deviation_rate=np.where(up_phase,ush,dsh)
    cost=np.where(up_phase,cu,cd)
    deviation_gain=cost+(deviation_rate-rate)*h
    assert np.max(deviation_gain)<1.e-8 and np.min(ell)>-1.e-8 and np.min(bonus)>-1.e-12
    assert abs(bonus[0])<1.e-15 and np.all(w>=0)
    pk=maxabs(r*w[1:]-ell-rate*(bonus+w[:-1]-w[1:]))
    assert pk<1.e-7
    baseline_down=R/r*dsh/(r+ush+dsh)
    baseline_up=R/r*(r+dsh)/(r+ush+dsh)
    # Principal evaluation by first-event recursion, independent forward discounted
    # cashflow sum below. Both initial states are in this same acyclic policy graph.
    k=rate/(r+rate)
    segment=(R*up_phase-cost-ell)/(r+rate)-k*bonus
    principal=np.zeros(n+1)
    principal[0]=baseline_down
    for i in range(n):
        principal[i+1]=segment[i]+k[i]*principal[i]
    options={}
    for name,stages,b in (("up",n,baseline_up),("down",n-1,baseline_down)):
        reach=np.r_[1.,np.cumprod(k[:stages][::-1])]
        direct=float(reach[:-1]@segment[:stages][::-1]+reach[-1]*baseline_down)
        gross=(R*up_phase[:stages]-cost[:stages])/(r+rate[:stages])
        total_from_promise=float(reach[:-1]@gross[::-1]+reach[-1]*baseline_down-w[stages])
        assert reach[-1]>.4 and min(direct,total_from_promise)>b
        assert max(abs(principal[stages]-direct),abs(direct-total_from_promise))<2.e-7
        options[name]={"event_count":stages,"original_feasible_value":direct,"finite_optimum":direct,
                       "no_hire":b,"original_upper_bound":R/r,"initial_promise":float(w[stages]),
                       "discounted_terminal_reach":float(reach[-1]),"independent_net_cashflow":total_from_promise}
    return {"finite_program":"event-count contract ending on a breakdown; constant flow and success payment per observable phase; both initial machine states",
            "variables":3*n-1,"rows":2*n,"variable_breakdown":{"stage_promises":n,"flows":n,"event_payments_except_terminal":n-1},
            "row_breakdown":{"stage_promise_keeping":n,"stage_effort_incentive":n},
            "initial_states":options,"max_promise_balance_residual":pk,"max_shirking_advantage":float(np.max(deviation_gain)),
            "original_scope":"Feasible full-effort contract and original gross revenue bound for each initial machine state.",
            "optimality_in_finite_class":"Minimum initial promise via monotone backward lower envelope; common discount makes expected extra payments equal the initial promise."}
