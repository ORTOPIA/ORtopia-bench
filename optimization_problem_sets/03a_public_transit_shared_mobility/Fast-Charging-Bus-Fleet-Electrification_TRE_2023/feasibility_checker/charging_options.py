"""An exact selection model for charging configurations that share a compulsory stop."""
import argparse
import copy
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import time
import numpy as np


def option_family(data,n,seed):
    d=copy.deepcopy(data);rng=random.Random(seed);route=3;r=next(x for x in d["routes"] if x["route_id"]==route)
    catalogue=d["feasible_charging_scenarios"]["route_3"]
    bus="321D";charger=1;sc=catalogue["bus_"+bus]["charger_1"]
    anchor=sc[0]["required_charging_stops"][0]
    candidates=[j for j in r["stop_sequence"] if j!=anchor]
    symmetric=n>=20
    if symmetric:
        # Distinct new charging locations share route 3's existing road
        # segments. Splitting each segment preserves its length and running time.
        stops=r["stop_sequence"];distances=r["interstop_distances_km"]
        candidates=list(range(1000,1000+n))
        sequence=[stops[0]];segments=[]
        for i,distance in enumerate(distances):
            inserted=candidates[i::len(distances)]
            sequence.extend([*inserted,stops[i+1]])
            segments.extend([distance/(1+len(inserted))]*(1+len(inserted)))
        r.update(stop_sequence=sequence,interstop_distances_km=segments)
    options=sorted(rng.sample(candidates,n));p=d["completed_parameters"]
    original={x["stop_id"] for x in d["stops"]}
    for stop in options:
        key=str(stop)
        if stop not in original:
            d["stops"].append(dict(stop_id=stop,is_depot=False,u_pj=4,n_opj=0))
            # Each site can draw on the same candidate substation as the compulsory site.
            p["feasible_station_spots"][key]=list(p["feasible_station_spots"][str(anchor)])
            p["station_capital"][key]=round(p["station_capital"][str(anchor)]*rng.uniform(.90,1.12))
            p["station_operating"][key]=round(p["station_operating"][str(anchor)]*rng.uniform(.90,1.12))
            if symmetric:
                p["station_capital"][key]=p["station_capital"][str(anchor)]
                p["station_operating"][key]=p["station_operating"][str(anchor)]
                supply="T3-new-"+str(stop)
                d["substations"].append({"substation_id":supply,"p_t":800,"ccpst":d["cost_parameters"]["substation_capital_cost"]})
                p["feasible_station_spots"][key].append(supply)
        table=p["charging_minutes"].setdefault(key,{})
        for bname in catalogue:
            b=bname.removeprefix("bus_")
            for ckey in catalogue[bname]:
                c=ckey.removeprefix("charger_")
                table.setdefault(b,{})[c]=p["charging_minutes"][str(anchor)][b][c]
    d["cost_limits"]=d["cost_limits"][:1]
    d["charging_option_layout"]="mandatory-stop-subsets-v1"
    d["charging_options"]=dict(route=route,bus=bus,charger=charger,mandatory=anchor,optional=options)
    if symmetric:
        d["charging_options"]["interchangeable_optional_sites"]=True
        d["cost_limits"]=[{key:value*5+n*(1_000_000 if key=="cc" else 100_000) for key,value in d["cost_limits"][0].items()}]
    return d


def options_input(d,explicit=False):
    data=copy.deepcopy(d);cfg=data["charging_options"]
    r,b,c=cfg["route"],cfg["bus"],cfg["charger"];anchor=cfg["mandatory"];opts=cfg["optional"]
    if len(opts)!=len(set(opts)) or anchor in opts:raise ValueError("Invalid charging-stop identities")
    if explicit:
        if len(opts)>10:raise ValueError("Explicit enumeration is for direct small-model crosschecks")
        sets=[[anchor]+[j for t,j in enumerate(opts) if code&(1<<t)] for code in range(1<<len(opts))]
    else:sets=[[j] for j in [anchor,*opts]]
    data["feasible_charging_scenarios"]["route_"+str(r)]["bus_"+b]["charger_"+str(c)]=[
        dict(scenario_id=s+1,required_charging_stops=stops) for s,stops in enumerate(sets)]
    return data


def options_source():
    if "_load_component" in globals():return _load_component("solver_code/solver_repaired.py")
    spec=importlib.util.spec_from_file_location("native_bus_electrification",Path(__file__).resolve().parents[1] / "solver_code" / "solver_repaired.py")
    source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source);return source


def check_matrix(m,values,objective):
    variables=m.getVars();constraints=m.getConstrs();names=[v.VarName for v in variables]
    if len(names)!=len(set(names)) or set(names)!=set(values):raise ValueError("Incomplete or duplicate decision names")
    if any(type(values[k]) not in (int,float) for k in names):raise ValueError("Nonnumeric bus decision")
    vector=np.asarray([values[k] for k in names],dtype=float)
    if not np.isfinite(vector).all() or not math.isfinite(objective):raise ValueError("Nonfinite bus decision")
    resid=m.getA()@vector-np.asarray(m.getAttr("RHS",constraints));sense=np.array(m.getAttr("Sense",constraints))
    rows=np.where(sense=="=",np.abs(resid),np.where(sense=="<",resid,-resid))
    mask=np.array(m.getAttr("VType",variables))!="C"
    err=max(0.,float(np.max(rows)),float(np.max(m.getAttr("LB",variables)-vector)),float(np.max(vector-m.getAttr("UB",variables))),
            float(np.max(np.abs(vector[mask]-np.rint(vector[mask])))))
    obj=float(np.dot(m.getAttr("Obj",variables),vector)+m.ObjCon)
    return dict(passed=bool(err<=1e-5 and abs(obj-objective)<=1e-5),maximum_violation=err,objective_recomputed=obj)


def options_model(d,source,deadline,submission=None,explicit=False,witness_size=None,*,audit=None,budget_index=0):
    cfg=d["charging_options"];r,b,c=cfg["route"],cfg["bus"],cfg["charger"];k=len(cfg["optional"])
    def handle(model,ys,active,cap,oper):
        model.Params.OutputFlag=0;model.Params.Threads=1;model.Params.IntFeasTol=1e-9;model.Params.FeasibilityTol=1e-8
        group=(r,b,c);n=1<<k
        if not explicit:
            base=ys[r,b,c,1]
            model.addConstr(active[group]<=base,"active_requires_mandatory_charging")
            for s in range(2,k+2):model.addConstr(ys[r,b,c,s]<=base,"optional_requires_mandatory_"+str(s))
        if witness_size is not None:
            model.addConstr(active[group]==1)
            model.addConstr(base==1)
            for s in range(2,k+2):model.addConstr(ys[r,b,c,s]==int(s-2<witness_size))
            model.Params.SolutionLimit=1
        model.update();native=dict(variables=model.NumVars,constraints=model.NumConstrs)
        original=native if explicit else dict(variables=native["variables"]+2*n+k*(n//2)-2*(k+1),
            constraints=native["constraints"]+n-2*(k+1))
        if audit is not None:
            return audit(model)
        if submission is not None:
            values=json.loads(submission["charging_plan"])
            return check_matrix(model,values,submission["objective"]),native
        model.Params.TimeLimit=max(.01,deadline-time.monotonic());model.optimize()
        if not model.SolCount:raise ValueError("No electric fleet plan, native status "+str(model.Status))
        vals={v.VarName:v.X for v in model.getVars()};obj=model.ObjVal
        checked=check_matrix(model,vals,obj)
        if not checked["passed"]:raise ValueError(checked)
        out=dict(status="optimal" if model.Status==2 and abs(model.ObjBound-obj)<1e-7 else "feasible",objective=obj,
            best_bound=model.ObjBound,charging_plan=json.dumps(vals,separators=(",",":"),allow_nan=False),validation=checked,
            solver_metadata=dict(source_variables=original["variables"],source_constraints=original["constraints"],
              reduced_model={**native,"scope":"Equivalent charging-option master with all other original fleet and infrastructure rows"},
              solver_seconds=model.Runtime,native_status=model.Status),budget_usage=dict(cc=cap.getValue(),uoc=oper.getValue()))
        return out
    return source._solve_budget(options_input(d,explicit),budget_index,deadline,handle)


def check_charging_options(d,candidate):
    try:
        checked,_=options_model(d,options_source(),time.monotonic()+3600,candidate)
        return checked
    except (KeyError,TypeError,ValueError,IndexError,OverflowError) as exc:return dict(passed=False,errors=[str(exc)])


def run_options():
    p=argparse.ArgumentParser();p.add_argument("--charging-options",action="store_true");p.add_argument("--scale",choices=["large"],default="large")
    p.add_argument("--size",type=int,required=True);p.add_argument("--seed",type=int,required=True);p.add_argument("--time-limit",type=float,default=3600);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    end=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=option_family(embedded_data_json(_template_files("instances/I001")[0]),a.size,a.seed);source=options_source()
    pilot=options_model(d,source,end)
    budgets=[pilot["budget_usage"]]
    if d["charging_options"].get("interchangeable_optional_sites"):
        for m in range(a.size+1):
            witness=options_model(d,source,end,witness_size=m)
            budgets.append(witness["budget_usage"])
    d["cost_limits"]=[{key:max(b[key] for b in budgets)*(1.003 if key=="cc" else 1.001)+1 for key in pilot["budget_usage"]}]
    answer=options_model(d,source,end)
    if len(budgets)>1:
        answer["charging_pattern_evidence"]=dict(optional_sites=a.size,positive_fleet_feasible_cardinalities=list(range(a.size+1)),selectable_patterns=1<<a.size,
            symmetry="The new sites have identical cost, plug limits, charging times, and substation choices up to a permutation of their equally rated local substations. All use the same route and budgets.")
    if not check_charging_options(d,answer)["passed"] or time.monotonic()>=end:raise ValueError("Electric fleet result or budget")
    a.out.mkdir(exist_ok=True,parents=True)
    for name,item in (("instance",d),("solution",answer)):
        (a.out/(name+".json")).write_text(json.dumps(item,separators=(",",":"),allow_nan=False),encoding="utf-8")
