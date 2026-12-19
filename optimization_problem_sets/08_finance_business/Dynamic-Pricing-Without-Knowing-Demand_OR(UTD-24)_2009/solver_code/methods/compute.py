"""Solve the finite approximation and separately attach the original problem's certificate."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import time
from finite_model import ROOT,read,write,data,digest,evaluate,history_count,registered_directory
from policy_dp import solve_dual
from gurobi_check import full,fixed_policy
from sparse_gurobi import sparse_full
from pruned import optimize
from small_exact import exact_value


def solve(path,out,time_limit=120):
    started=time.perf_counter(); d=read(path); x,B,P,J=data(d)
    N=history_count(x,tuple(B));assert (3*N+1,N+2)==(d["size_count"]["variables"],d["size_count"]["structural_rows"])
    pi,_,safe_lo,inc,cert=solve_dual(d); before=inc
    reduced=None
    if d["size"]=="large":
        selected,native=sparse_full(d,pi,min(time_limit,12))
        _,original_ratios=evaluate(selected,d)
        if 1-min(original_ratios)<inc:
            pi,inc=selected,1-min(original_ratios)
        selected,reduced=optimize(d,pi,cert,inc,time_limit)
    else:
        selected,native=full(d,pi,time_limit)
    _,ratios=evaluate(selected,d); native_exact=1-min(ratios)
    if native_exact<=inc:pi,inc=selected,native_exact
    expected,ratios=evaluate(pi,d);lp=fixed_policy(d,pi)
    assert max(abs(float(v)-q) for v,q in zip(ratios,lp["expected_normalized_revenues"]))<1e-7
    assert safe_lo<=inc
    exact=None
    if d["size"]=="small":
        exact,count=exact_value(d)
        assert exact==inc, "Gurobi and rational Pareto-frontier minimax optimum disagree"
    proven=exact is not None
    digits={"safe_dual_regret_lower":float(safe_lo),"attained_regret":float(inc),
            "safe_lower_exact_rational":str(safe_lo),"attained_regret_exact_rational":str(inc),
            "safe_gap":float(inc-safe_lo),"initial_dual_policy_regret":float(before)}
    if proven:digits.update(exact_minimax_regret=str(exact),pareto_frontier_points=count)
    orig=registered_directory(d["size"],d["instance_id"])/"original_reference.json"
    original=read(orig)
    source=registered_directory(d["size"],d["instance_id"])/"original_instance.json"
    if (original["instance_sha256"]!=digest(source) or
        original["model_sha256"]!=digest(ROOT/"mathematical_model.tex") or
        read(source)["parameters"]!=d["original_parameters"]):
        raise ValueError("Original-model certificate differs from these input parameters or model")
    final_native=reduced if reduced and reduced.get("status")=="OPTIMAL" else native
    status=("EXACT_RATIONAL_OPTIMUM" if proven else "GUROBI_OPTIMAL_WITHIN_TOLERANCE" if final_native["status"]=="OPTIMAL" else "BOUNDED")
    if final_native["status"]=="OPTIMAL":
        gurobi_value=final_native.get("attained_regret",final_native.get("minimax_regret_incumbent"))
        assert abs(float(inc)-gurobi_value)<1e-7, "Native objective differs from exact policy replay"
    result={"instance_id":d["instance_id"],"instance_sha256":digest(path),"finite_solver_status":status,
            "scale":d["size_count"],"epochs":len(B),"finite_certificate":digits,
            "curve_specific_expected_revenue":[str(z) for z in expected],
            "curve_specific_regret":[str(1-z) for z in ratios],"bound_mix_priors":cert,
            "policy_tree":pi,"policy_encoding":"[action, no sale child, sale child]; null means end/sold out; actions 0 and 1 quote 6 and 10; 2 uses the instance shutoff price.",
            "full_gurobi":native,"gurobi_pruned_equivalent":reduced,"gurobi_fixed_policy_check":lp,
            "original_model":{"certificate_file":orig.relative_to(ROOT).as_posix(),"certificate_sha256":digest(orig),
                  "original_minimax_value":None,"original_regret_bounds":[original["lower_bound"],original["upper_bound"]],
                  "original_policy":original["reference_policy"],"unconditional":True},
            "elapsed_seconds":time.perf_counter()-started}
    write(out,result);return result


