import numpy as np

def maxabs(a):
    return float(np.max(np.abs(a)))

def allocation(d):
    n,r,lam,high,b,ra,rp,c=[d[k] for k in
                             ("n_agents","rho","lambda_effort","lambda_shirk","b","R_agent","R_principal","C")]
    beta=b/(high-lam)
    slope=ra/(r+n*lam)
    # The unrestricted finite class has independent per-state flows and allocations.
    # A cyclic redistributive feasible optimiser (identical primitives for every
    # agent) is selected analytically from the optimal face. Own events cost a share.
    offsets=np.arange(n)
    weights=1+(offsets*d["rotation_multiplier"]+d["rotation_salt"])%(n+1)
    weights[0]=0
    weights=weights/np.sum(weights)
    agents=np.arange(n)
    x=weights[(agents[None,:]-agents[:,None])%n]
    assert np.all(x>=0) and maxabs(np.sum(x,axis=1)-1)<1.e-12
    w=slope*(x+lam*np.sum(x,axis=0)/r)
    initial_shares=np.full(n,1/n)
    wi=slope*initial_shares+lam*w.sum(axis=0)/(r+n*lam)
    # Full sum over event authors is n*W_si - sum_j W_ji. Never create an
    # n^3 array. Diagonal(j=i) is the economically relevant unilateral penalty.
    jump_sum=n*w-w.sum(axis=0)
    own_penalty=w-np.diag(w)[None,:]
    ic=own_penalty-beta*x
    pk=r*w-ra*x+lam*jump_sum
    ic0=wi-np.diag(w)-beta*initial_shares
    assert maxabs(pk)<1.e-9 and maxabs(r*wi-ra*initial_shares+lam*(n*wi-w.sum(axis=0)))<1.e-9
    assert np.min(ic)>-1.e-12 and np.min(ic0)>0 and np.max(w)<d["W_max"] and np.min(w)>0
    assert np.min(ic[x>0])>0
    # Independent value evaluation under perpetual unilateral shirking at i. For
    # each i, the resolvent of the last-event chain has one column-dependent rate.
    rate_sum=n*lam+(high-lam)
    instant_shirk=(ra+b)*x
    weighted=lam*instant_shirk.sum(axis=0)+(high-lam)*np.diag(instant_shirk)
    always_shirk=(instant_shirk+weighted/r)/(r+rate_sum)
    initial_shirk=((ra+b)*initial_shares+weighted/r)/(r+rate_sum)
    assert np.min(w-always_shirk)>-1.e-12 and np.min(wi-initial_shirk)>0
    assert np.max(b*x-(high-lam)*own_penalty)<1.e-12
    target=(rp-lam*c)/r
    # Independent original return from discounted allocations, expected incident
    # losses and initial promises under Theorem 4.1's accounting identity (2.6).
    indirect=(rp+ra-lam*c)/r-np.sum(wi)
    assert abs(indirect-target)<1.e-11
    return {"finite_program":"stationary public last-event-state contracting LP, including a separate no-event-yet state",
            "variables":3*n*(n+1),"rows":(2*n+1)*(n+1),
            "variable_breakdown":{"state_agent_allocations":n*(n+1),"state_agent_promises":n*(n+1),"state_agent_flow_wages":n*(n+1)},
            "row_breakdown":{"resource_conservation":n+1,"state_agent_promise_keeping":n*(n+1),"state_agent_unilateral_incentives":n*(n+1)},
            "agents":n,"payoff":target,"finite_optimum":target,"original_optimal_value":target,
            "original_scope":"All adapted EIC contracts in (2.6). Nonnegative payments give the upper bound; constructed event-responsive allocations attain it with zero payments.",
            "original_upper_bound":target,"max_PK_residual":maxabs(pk),"min_active_agent_IC_slack":float(np.min(ic[x>0])),
            "min_initial_always_shirk_loss":float(np.min(wi-initial_shirk)),
            "min_promise":float(w.min()),"max_promise":float(w.max()),"profit_via_initial_promises":float(indirect)}
