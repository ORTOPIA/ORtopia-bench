def policy_for(instance, ref, evidence):
    return {"kind":"full-effort contract with restart", "stage_promise":ref["result"]["stage_promise"],
            "stages":instance["grid_or_stage_count"], "cooldown_salt":instance["cooldown_salt"],
            "rule":"Restart and work at each of n stages, zero-based j. For j<n-1 set delta=1-(1/4+((773*j+cooldown_salt) mod n)/n)/n, suspend for -log(delta)/r after success, then restart; end working permanently after final success. The success payment is (1+rho/mu)*stage_promise minus the continuation promise stage_promise*delta^2 (zero at the final success)."}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
