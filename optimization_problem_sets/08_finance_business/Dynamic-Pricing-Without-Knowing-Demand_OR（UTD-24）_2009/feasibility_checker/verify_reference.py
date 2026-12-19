"""Independently count information sets and propagate a published policy's two exact path laws."""
from collections import defaultdict
from fractions import Fraction as F
import argparse
import runpy
from finite_model import ROOT,read,write,digest,TARGET,registered_directory
from small_exact import exact_value


def verify(path,sol):
    d,r=read(path),read(sol); orig=path.parent/"original_reference.json"
    src=path.parent/"original_instance.json"
    assert read(src)["parameters"]==d["original_parameters"] and digest(src)==read(orig)["instance_sha256"]
    assert r["original_model"]["certificate_sha256"]==digest(orig) and r["instance_sha256"]==digest(path)
    assert read(orig)["model_sha256"]==digest(ROOT/"mathematical_model.tex")
    assert r["original_model"]["original_regret_bounds"]==[read(orig)["lower_bound"],read(orig)["upper_bound"]]
    x=d["original_parameters"]["initial_inventory"];B=d["order_batch_units"];dur=list(map(F,d["epoch_durations"]))
    mass={x:1};n=0
    for b in B:
        nxt=defaultdict(int)
        for k,m in mass.items():
            n+=m
            nxt[k]+=3*m
            if k>b:nxt[k-b]+=2*m
        mass=nxt
    assert n==d["size_count"]["reachable_nonterminal_histories"]
    full=r["full_gurobi"]
    assert (n+2,3*n+1,3*n)==(full["structural_rows"],full["variables"],full["binary"])
    assert min(n+2,3*n+1)>TARGET[d["size"]]
    revenues=[];J=list(map(F,d["benchmark_original_eq5"]))
    for curve,benchmark in zip(d["demand_curves"],J):
        total=F(0);end_mass=F(0)
        layer=[(r["policy_tree"],x,F(1))]
        for t,batch in enumerate(B):
            nxt=[]
            for node,k,m in layer:
                if k==0:
                    assert node is None;end_mass+=m;continue
                a,no,yes=node
                assert a in (0,1,2)
                if a==2:
                    assert yes is None
                    nxt.append((no,k,m));continue
                price=d["ordinary_prices"][a]
                q=(curve["A"]-curve["B"]*price)*dur[t]/batch
                sold=min(k,batch);total+=m*q*sold*price
                nxt.extend(((no,k,m*(1-q)),(yes,k-sold,m*q)))
            layer=nxt
        assert end_mass+sum(z[2] for z in layer)==1 and all(z[0] is None for z in layer)
        revenues.append(total)
    assert list(map(F,r["curve_specific_expected_revenue"]))==revenues
    regret=max(1-v/j for v,j in zip(revenues,J)); f=r["finite_certificate"]
    assert regret==F(f["attained_regret_exact_rational"]) and F(f["safe_lower_exact_rational"])<=regret
    reduced=r["gurobi_pruned_equivalent"]
    if reduced and reduced["status"]=="OPTIMAL":
        assert abs(float(regret)-reduced["lower_regret_bound"])<1e-7
    if full["status"]=="OPTIMAL":
        assert abs(float(regret)-full["minimax_regret_bound"])<1e-7
    if "exact_minimax_regret" in f:
        assert F(f["exact_minimax_regret"])==regret==exact_value(d)[0]
    check=r["gurobi_fixed_policy_check"]
    assert check["status"]=="OPTIMAL" and abs(1-check["guaranteed_ratio"]-float(regret))<1e-8
    return {"id":d["instance_id"],"epochs":len(B),"variables":3*n+1,"structural_rows":n+2,
            "finite_status":r["finite_solver_status"],"finite_regret":float(regret),
            "full_mip_status":full["status"],"reduced_mip_status":reduced["status"] if reduced else None,
            "reduced_variables":reduced["variables"] if reduced and "variables" in reduced else None,
            "reduced_rows":reduced["structural_rows"] if reduced and "structural_rows" in reduced else None,
            "solver_seconds":r["elapsed_seconds"],"original_regret_bounds":r["original_model"]["original_regret_bounds"],
            "solution_sha256":digest(sol)}
