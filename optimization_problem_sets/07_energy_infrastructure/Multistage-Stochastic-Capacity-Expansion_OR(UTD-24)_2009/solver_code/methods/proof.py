"""Independently certify a compact original MP solution without importing the solver or generator."""
import argparse
import base64
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import numpy as np


def need(ok, message):
    if not ok:
        raise ValueError(message)


def verify(ip, op):
    raw = ip.read_bytes()
    instance = json.loads(raw)
    result = json.loads(op.read_bytes())
    need(sha256(raw).hexdigest() == result["instance_sha256"] and
         instance["instance_id"] == result["instance_id"] and result["status"] == "OPTIMAL",
         "wrong instance or status")
    stages = instance["levels"]
    T = len(stages)
    N = sum(len(stage["demand"]) for stage in stages)
    need(instance["stages"] == T and N == (1 << T)-1, "invalid tree")
    per_tier_minimum = {"small":100, "medium":10000, "large":1000000}[instance["size"]]
    selectors = links = states = 0
    den = 1 << (T-1)
    safe_bound = 0
    for t,s in enumerate(stages, 1):
        need(set(s) == {"demand","productive_cost","fallback_cost","expansion_cost"}
             and all(len(v)==1<<(t-1) and all(type(i) is int and i>=0 for i in v) for v in s.values())
             and all(a < b for a,b in zip(s["productive_cost"],s["fallback_cost"])), "invalid primitives")
        selectors += len(s["demand"]) * (1 << t)
        links += len(s["demand"]) * t
        safe_bound += den*(max(s["expansion_cost"]) + max(s["demand"])*max(s["fallback_cost"]))
    need(safe_bound < 1<<60, "certificate arithmetic range exceeded")
    counts = dict(grants=N, selectors=selectors, binary_variables=selectors+N,
                  ancestor_link_rows=links, selection_rows=N, structural_constraints=links+N)
    need(counts == result["original_mp"] == instance["size_counts"] and
         min(counts["binary_variables"],counts["structural_constraints"])>per_tier_minimum,
         "incorrect model size")
    packed = base64.b64decode(result["witness"]["grant_bits_base64"], validate=True)
    allbits = np.unpackbits(np.frombuffer(packed,dtype=np.uint8),bitorder="little")
    need(len(packed)==(N+7)//8 and not np.any(allbits[N:]), "wrong grant support or tail padding")
    x = np.concatenate(([0],allbits[:N])).astype(np.int64)

    def primal(x, native_indices=None):
        total = 0
        words = np.zeros(N+1,dtype=np.int64)
        max_requested = 0
        for t,stage in enumerate(stages,1):
            first = 1<<(t-1)
            ids = np.arange(first,2*first)
            if native_indices is None:
                words[ids] = 2*words[ids//2]+x[ids]
            else:
                words[ids] = native_indices[first-1:2*first-1]-1
            selected = words[ids]
            need(np.all((selected>=0)&(selected<1<<t)), "selector index outside J")
            used = np.zeros(first,dtype=np.int64)
            for offset in range(t):
                request = (selected>>offset)&1
                need(np.all(request <= x[ids>>offset]), "equation (13) failed")
                used += request
            demand,a,b,c = (np.asarray(stage[k],dtype=np.int64) for k in
                            ("demand","productive_cost","fallback_cost","expansion_cost"))
            y = np.minimum(demand,used)
            z = demand-y
            need(np.all((y>=0)&(z>=0)&(y+z==demand)&(y<=used)), "operating feasibility failed")
            need(np.all((demand-y)*(used-y)==0), "productive service can replace costlier fallback")
            total += int(np.sum(c*x[ids]+a*y+b*z)) * (1<<(T-t))
            max_requested = max(max_requested,int(used.max()))
        return total, max_requested

    primal_value, max_use = primal(x)
    cert = op.parent / result["certificate"]["file"]
    need(sha256(cert.read_bytes()).hexdigest()==result["certificate"]["sha256"], "certificate bytes changed")
    strict = ties = 0
    child = None
    with np.load(cert,allow_pickle=False) as z:
        need(set(z.files)=={f"stage_{t}" for t in range(1,T+1)}, "incomplete potential certificate")
        for t in range(T,0,-1):
            s = stages[t-1]
            phi = 1<<(T-t)
            count = len(s["demand"])
            D,A,B,C = (np.asarray(s[name],dtype=np.int64) for name in
                       ("demand","productive_cost","fallback_cost","expansion_cost"))
            W = z[f"stage_{t}"]
            need(W.dtype==np.int64 and W.shape==(count,t) and np.all((W>=0)&(W<=safe_bound)),
                 "invalid bound values or dimensions")
            for k in range(t):
                attain = np.zeros(count, dtype=np.uint8)
                for g in (0,1):
                    # All-granted requests give the minimum local price for fixed grants.
                    upper = phi*(g*C+B*D-(B-A)*np.minimum(D,k+g))
                    if child is not None:
                        upper += child[0::2,k+g]+child[1::2,k+g]
                    need(np.all(W[:,k]<=upper), "dual lower-bound inequality violated")
                    attain += W[:,k] == upper
                need(np.all(attain>=1), "no attaining action for a Bellman minimum")
                strict += int(np.sum(attain==1))
                ties += int(np.sum(attain==2))
            states += W.size
            child = W
    lower = int(child[0,0])
    need(states==result["dp_states"] and 2*states==result["dp_actions"], "DP size mismatch")
    need(primal_value==lower==result["objective_numerator"] and den==result["objective_denominator"],
         "original-feasible primal and certified global lower bound differ")
    need(Fraction.from_float(float(result["objective_value"])) == Fraction(lower,den), "reported cost mismatch")
    native = result.get("native")
    if instance["size"] == "small":
        need(native and result["full_mp_materialized"] and native["raw_status"]==2 and native["mip_gap"]==0
             and native["native_variables"]==native["native_binary_variables"]==counts["binary_variables"]
             and native["native_structural_constraints"]==counts["structural_constraints"], "native size/status mismatch")
        need(len(native["grants"])==N and all(v in (0,1) for v in native["grants"])
             and len(native["selected_column_indices_1based"])==N, "invalid native variables")
        observed,_ = primal(np.array([0,*native["grants"]],dtype=np.int64),
                            np.asarray(native["selected_column_indices_1based"],dtype=np.int64))
        need(observed==lower and native["objective"]==native["bound"]==lower/den, "native solution mismatch")
    else:
        need(not native and not result["full_mp_materialized"], "incorrect backend classification")
    return dict(instance_id=instance["instance_id"], tier=instance["size"], passed=True, status="OPTIMAL",
                binary_variables=counts["binary_variables"], structural_constraints=links+N,
                selector_count=selectors, nodes=N, request_link_rows_verified=links, selection_rows_verified=N,
                lower_bound=str(Fraction(lower,den)), original_primal=str(Fraction(primal_value,den)),
                dp_state_count=states, certificate_inequalities_checked=2*states,
                strict_state_choices=strict, tied_state_choices=ties, expanded_nodes=int(x.sum()),
                unexpanded_nodes=N-int(x.sum()), max_expansions_used_on_one_path=max_use,
                native_full_model=bool(native), objective=lower/den, solver_wall_seconds=result["wall_seconds"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", required=True, type=Path)
    parser.add_argument("--solution", required=True, type=Path)
    a = parser.parse_args()
    print(json.dumps(verify(a.instance,a.solution), indent=2))
