def policy_for(instance, ref, evidence):
    return {"kind": "paper_adp", "fitted_policy": "fitted_policy.json",
            "fitted_policy_sha256": ref["policy"]["fit_sha256"],
            "action_encoding": ref["policy"]["action_encoding"]}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
