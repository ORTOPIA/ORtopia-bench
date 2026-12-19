"""Original MP feasibility and exact cost for a submitted grant/column policy."""
import base64
from fractions import Fraction
import numpy as np


def evaluate(data, policy):
    n = 2**data["stages"]-1
    grant_raw = base64.b64decode(policy["grant_bits_base64"], validate=True)
    if len(grant_raw) != (n+7)//8:
        raise ValueError("Invalid number of grant bits")
    bits = np.unpackbits(np.frombuffer(grant_raw, dtype=np.uint8), bitorder="little")
    if any(bits[n:]):
        raise ValueError("Nonzero grant padding")
    grants = np.r_[0,bits[:n]].astype(np.int64)
    if policy.get("selector_encoding") == "all_granted":
        if set(policy) != {"grant_bits_base64","selector_encoding"}:
            raise ValueError("Unexpected policy fields")
        given = None
    elif policy.get("selector_encoding") == "indices_1based":
        if set(policy) != {"grant_bits_base64","selector_encoding","indices"}:
            raise ValueError("Unexpected policy fields")
        given = policy["indices"]
        if (not isinstance(given,list) or len(given)!=n or
                any(type(v) is not int or not 1<=v<=2**data["stages"] for v in given)):
            raise ValueError("Invalid column index array")
    else:
        raise ValueError("Unknown selector encoding")
    words = np.zeros(n+1, dtype=np.int64)
    total = 0
    for t,level in enumerate(data["levels"],1):
        first=2**(t-1)
        nodes=np.arange(first,2*first)
        words[nodes] = 2*words[nodes//2]+grants[nodes] if given is None else np.array(given[first-1:2*first-1])-1
        selected=words[nodes]
        if np.any((selected<0)|(selected>=2**t)):
            raise ValueError("Selected column is absent at its node")
        capacity=np.zeros(first,dtype=np.int64)
        for j in range(t):
            requested=(selected>>j)&1
            if np.any(requested>grants[nodes>>j]):
                raise ValueError("Selected column requests an unauthorized expansion")
            capacity+=requested
        d,a,b,c=(np.asarray(level[k],dtype=np.int64) for k in
                 ("demand","productive_cost","fallback_cost","expansion_cost"))
        productive=np.minimum(d,capacity)
        total+=int(np.sum(c*grants[nodes]+a*productive+b*(d-productive)))*2**(data["stages"]-t)
    return Fraction(total,2**(data["stages"]-1))


def evaluation(value):
    return {"value":str(value),"value_type":"exact_policy_cost",
            "value_scope":"Expected discounted expansion and operating cost in the registered complete MP."}


def public_result(instance, raw):
    variables={"grant_bits_base64":raw["witness"]["grant_bits_base64"],"selector_encoding":"all_granted"}
    value=evaluate(instance,variables)
    if value!=Fraction(raw["objective_numerator"],raw["objective_denominator"]):
        raise ValueError("Original MP policy cost disagrees with the certified optimum")
    return {"instance_id":instance["instance_id"],"status":"OPTIMAL","objective_value":float(value),
            "variables":variables,"reference_evaluation":evaluation(value),
            "solver_metadata":{"instance_sha256":raw["instance_sha256"],"size":raw["original_mp"],
                               "exact_lower_bound":str(value),"certificate":raw["certificate"],
                               "full_master_materialized":raw["full_mp_materialized"]}}
