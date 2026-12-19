def policy_for(instance, ref, evidence):
    return {"initial_allocation": "1/n to every agent",
            "after_event": "Give agent i normalized weight w[(i-j) mod n] after the most recent event of agent j. w[0]=0; w[k]=1+(k*rotation_multiplier+rotation_salt) mod (n+1) for k>0.",
            "wage":0, "n": instance["n_agents"], "rotation_multiplier":instance["rotation_multiplier"],
            "rotation_salt":instance["rotation_salt"]}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
