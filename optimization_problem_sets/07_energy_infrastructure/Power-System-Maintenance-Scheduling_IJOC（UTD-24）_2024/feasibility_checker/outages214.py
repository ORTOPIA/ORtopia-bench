"""P0214 registered large-instance feasibility checks."""

import numpy as np

def success(probs,allowed,denominator):
    # Coefficients of the Poisson-binomial generating polynomial, truncated
    # above the allowed number of failures. All values are exact integers.
    coeffs=[1]+[0]*allowed
    for probability in probs:
        p=int(probability)
        coeffs=[v*(denominator-p)+(coeffs[i-1]*p if i else 0) for i,v in enumerate(coeffs)]
    return sum(coeffs)

def emergency(a,when):
    same=when[a["asset"]]==a["period"]
    required=(same*a["loss"]).sum(axis=2,dtype=np.int32)-a["reserve"]
    return np.maximum(0,required.max(axis=1))

def verify(d,a,sol):
    H,T=d["components"],d["periods"];x=np.asarray(sol["selection"]);th=np.asarray(sol["reserve_cost"])
    if x.shape!=(H,T+1) or th.shape!=(d["scenarios"],) or not np.isfinite(x).all() or not np.isfinite(th).all():
        return dict(passed=False,objective=0)
    when=x.argmax(axis=1);ideal=np.eye(T+1)[when]
    error=float(np.max(abs(x-ideal)));D=d["probability_denominator"];G=d["generators"]
    probs=a["risk"][np.arange(H),np.minimum(when,T-1)]
    g=success(probs[:G],d["generator_failure_limit"],D);l=success(probs[G:],d["line_failure_limit"],D)
    scenario=emergency(a,when);violation=float(np.max(scenario-th,initial=0))
    return dict(passed=bool(error<1e-5 and violation<1e-5 and g*l*100>=d["required_reliability_percent"]*D**H),
                objective=float(np.sum(a["scheduled_cost"]*x)+np.mean(th)),minimum_recourse_objective_for_chosen_schedule=float(a["scheduled_cost"][np.arange(H),when].sum()+scenario.mean()),
                exact_joint_reliability_numerator=str(g*l),exact_joint_reliability_denominator=str(D**H),
                selection_error=error,max_recourse_shortfall=violation)
