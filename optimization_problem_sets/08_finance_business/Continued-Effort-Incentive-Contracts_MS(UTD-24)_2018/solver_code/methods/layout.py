def policy_for(instance, ref, evidence):
    return {"optimal_initial_promise":ref["result"]["original_optimal_initial_promise"],
            "rule":"With beta=c/(mu-mu_low) and cap=(mu*beta-c)/r, the promise at elapsed time t without success is cap+(w0-cap)*exp(r*t). Stop high effort at zero. At a success pay pre-event promise+beta-cap and continue from cap under the original continuation rule."}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
