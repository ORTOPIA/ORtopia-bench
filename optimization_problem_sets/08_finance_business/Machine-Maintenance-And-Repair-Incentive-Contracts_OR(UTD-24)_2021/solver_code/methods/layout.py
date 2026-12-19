def policy_for(instance, ref, evidence):
    return {"kind":"event-count full-effort contract", "event_count_by_initial_state":{
            key: s["event_count"] for key,s in ref["result"]["initial_states"].items()},
            "rule":"Start in the observed machine state. Alternate up/down states on failures/repairs. For j remaining phases, j odd is up. w[0]=0; w[j]=w[j-1]+bu if odd, else max(mu_down*bd/r,mu_down*w[j-1]/(r+mu_down)). Here bu=c_up/(mu_up_shirk-mu_up) and bd=c_down/(mu_down-mu_down_shirk). At phase j use jump h=-bu if up else max(bd,w[j-1]-w[j]); pay flow r*w[j]-rate*h and bonus h+w[j]-w[j-1] on transition. End the contract at j=0."}

def scalar_objective(value):
    if isinstance(value,(float,int)):
        return value
    if isinstance(value,dict):
        for name in ("value_decimal","decimal","mean"):
            if name in value:
                return value[name]
    # A cost interval and a vector conditional on environment/initial state do not have a unique scalar value.
    return None
