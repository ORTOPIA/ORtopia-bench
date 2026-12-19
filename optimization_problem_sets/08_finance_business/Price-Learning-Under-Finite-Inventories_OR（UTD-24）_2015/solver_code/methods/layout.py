def policy_for(instance, ref, evidence):
    return {"policy_file":"policy.npz", "policy_sha256":evidence["policy.npz"],
            "key_encoding":"Each period's sorted keys are stock*32^4 + n_no_sale_at_price_0 + 32*n_sale_at_price_0 + 32^2*n_no_sale_at_price_1 + 32^3*n_sale_at_price_1. Actions index the public design prices. A stockout gives no additional observation.",
            "public_prices":instance["design"]["prices"]}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
