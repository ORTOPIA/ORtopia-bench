import math

import numpy as np

from scipy.special import roots_legendre

def maxabs(a):
    return float(np.max(np.abs(a)))

def continued(d):
    # Upwind generator for deterministic downwards drift with positive jumps to the cap.
    n,r,mu,c,R=d["grid_or_stage_count"],d["r"],d["mu"],d["c"],d["R"]
    beta=c/(mu-d["mu_low"])
    cap=(mu*beta-c)/r
    upper=(mu*R-c)/r
    low=d["mu_low"]*R/r
    assert beta>=cap>0 and d["rho"]==r and upper>low
    value=np.empty(n+1)
    value[0]=low
    for j in range(1,n):
        drift=r*(n-j)
        value[j]=(drift*value[j-1]+mu*upper+mu*R-c)/(r+mu+drift)
    value[n]=upper
    grid=np.linspace(0.,cap,n+1)
    objective=value-grid
    pick=int(np.argmax(objective))
    z=float(objective[pick])
    field=value[1:-1]
    lhs=(r+mu)*field-mu*upper+r*(n-np.arange(1,n))*(field-value[:-2])
    residual=maxabs(lhs-(mu*R-c))
    assert residual<1.e-6 and 0<pick<n and z>=np.max(objective)
    # Original differential equation becomes scalar. Its derivative vanishes at the
    # claimed optimum; strict concavity over the entire interval gives the upper bound.
    exponent=1+mu/r
    w_opt=cap*(1-(cap/((upper-low)*exponent))**(1/(exponent-1)))
    exact=lambda w: upper-(upper-low)*(1-w/cap)**exponent-w
    assert 0<w_opt<cap and upper-low>0
    deriv=(upper-low)*exponent/cap*(1-w_opt/cap)**(exponent-1)-1
    assert abs(deriv)<1.e-12
    err=maxabs(value-(upper-(upper-low)*(1-grid/cap)**exponent))
    # Certificate using first-success time T~Exp(mu), failure-free drift hits zero at
    # t=log(cap/(cap-w))/r. At a success, pay w_t+beta-cap; continue at cap.
    w=w_opt
    t_stop=-math.log1p(-w/cap)/r
    nodes,weights=roots_legendre(24)
    ts=t_stop*(nodes+1)/2
    score=cap+(w-cap)*np.exp(r*ts)
    discounted=np.exp(-(r+mu)*ts)*mu*(R-(score+beta-cap)+upper-cap)
    independent=(t_stop/2)*float(weights@discounted)+math.exp(-(r+mu)*t_stop)*low
    assert abs(independent-exact(w_opt))<1.e-11
    return {"finite_program":"upwind approximation of (13) plus epigraph of max over initial promises",
            "variables":n,"rows":2*n,"variable_breakdown":{"interior_societal_values":n-1,"objective_epigraph":1},
            "row_breakdown":{"interior_Kolmogorov_balances":n-1,"initial_contract_alternatives":n+1},
            "finite_optimum":z,"chosen_grid_index":pick,"max_row_residual":residual,
            "sup_error_versus_continuous_societal_value":err,
            "true_payoff_at_grid_choice":exact(float(grid[pick])),
            "original_scope":"Global optimum by Theorem 1 for the generated equal-discount, beta >= cap branch.",
            "original_optimal_initial_promise":w_opt,"original_optimal_value":exact(w_opt),
            "first_event_expected_payoff":independent}
