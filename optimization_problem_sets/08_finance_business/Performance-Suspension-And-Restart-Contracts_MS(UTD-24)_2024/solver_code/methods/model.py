import numpy as np

def maxabs(a):
    return float(np.max(np.abs(a)))

def restart(d):
    n=d["grid_or_stage_count"]
    r,rho,mu,lo,b,c,R,K=[d[k] for k in ("r","rho","mu","mu_low","b","c","R","K")]
    assert rho==2*r and c>=b and R*(mu-lo)>c and K>0
    k=mu/(r+mu)
    a=mu*(b/(mu-lo))/rho
    no_work=lo*R/r
    j=np.arange(n-1,dtype=np.int64)
    # Different holding periods from public completed count; delta = exp(-r*d_j).
    scale=0.25+((j*773+d["cooldown_salt"])%n)/n
    delta=1-scale/n
    next_w=np.r_[a*delta**2,0.]
    bonus=(1+rho/mu)*a-next_w
    h=bonus+next_w-a
    assert np.all(bonus>=0) and a<d["W_max"] and maxabs(mu*h-rho*a)<2.e-8
    assert np.min(h-b/(mu-lo))>=-1.e-14
    # Each coefficient of an independent promise in expected discounted bonus costs
    # after eliminating the PK equalities is a positive visitation weight times this.
    bracket=(mu+rho)/(mu+r)-delta
    assert bracket.min()>0 and (mu+rho)/(mu+r)>0
    backward=no_work
    for i in range(n-1,-1,-1):
        if i<n-1:
            backward=no_work*(1-delta[i])+delta[i]*(backward-K)
        backward=-c/(r+mu)+k*(R-bonus[i]+backward)
    hire=float(backward-K)
    prob=np.r_[1.,np.cumprod(k*delta)]
    terms=(-c/(r+mu)+k*(R-bonus))*prob
    forward=float(terms.sum()-K*prob.sum()+np.sum(prob[:-1]*k*no_work*(1-delta))+prob[-1]*k*no_work)
    assert abs(forward-hire)<1.e-7 and prob[-1]>0.05 and hire>no_work
    return {"finite_program":"event-count working stages with no-work cooldowns, public restart, permanent suspension at final success",
            "variables":2*n,"rows":2*n,"variable_breakdown":{"work_promises":n,"success_bonuses":n},
            "row_breakdown":{"work_promise_keeping":n,"work_incentive_constraints":n},
            "finite_optimum":hire,"no_work_value":no_work,"original_feasible_payoff":hire,
            "original_upper_bound":mu*R/r,"original_scope":"Population contracting unrestricted; finite contract is feasible. Upper bound drops all costs and uses maximum arrival rate.",
            "stage_promise":a,"min_discounted_last_stage_reach":float(prob[-1]),
            "max_promise_balance_residual":maxabs(mu*h-rho*a),"min_reduced_cost_factor":float(bracket.min()),
            "forward_expected_payoff":forward,"optimality_in_finite_class":"positive eliminated cost coefficient for every promise; all IC lower bounds attained"}
