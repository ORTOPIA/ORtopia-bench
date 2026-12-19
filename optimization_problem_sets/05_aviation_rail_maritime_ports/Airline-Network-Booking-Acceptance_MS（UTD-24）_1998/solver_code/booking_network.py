"""Two-stage airline booking on one shared hub and a ring of connecting legs."""
import hashlib
import math
import time

import numpy as np


def network_instance(identifier, seed, n=None):
    count = 1_000_000 + 2*(int(identifier[-2:])-1) if n is None else n
    if type(count) is not int or count<6 or count%2:
        raise ValueError("Use an even number of at least six connecting legs")
    return dict(m=count+1,n=count,k=2,T=2,
        x={"constant":1,"count":count+1},
        A={"encoding":"cyclic_connecting_leg_pair_and_even_product_hub",
           "connecting_legs":count,"hub_leg":count},
        request_law={"encoding":"positive_uniform_fare_by_product_and_stage","seed":seed,
                     "denominator":1<<(4*count-1).bit_length()},
        metadata={"instance_id":identifier,"size":"large","seed":seed,"generator":"code",
                  "layout":"connected_hub_booking","scale":count})


def network_law(data):
    n=data["n"]; meta=data["metadata"]
    if data!=network_instance(meta["instance_id"],meta["seed"],n):
        raise ValueError("Invalid network, inventory, or request law")
    raw=hashlib.shake_256(("airline-product-fares:"+str(meta["seed"])).encode()).digest(4*n)
    marks=np.frombuffer(raw,dtype=np.uint8).reshape(4,n)
    weights=1.0+(marks[:2]%3)
    maximum=64.0+(marks[2:]%32)+(np.arange(n,dtype=float)+0.5)/(1<<(n-1).bit_length())
    denominator=data["request_law"]["denominator"]
    if not np.all(weights.sum(axis=1)<denominator):
        raise ValueError("No-request event must have positive probability")
    return weights,maximum,denominator


def conflict_sums(mass):
    # Product i uses connecting legs i and i+1. All even products also use the hub.
    totals=np.roll(mass,1)+np.roll(mass,-1)
    totals[1::2]+=mass[1::2]
    totals[::2]+=mass[::2].sum()
    return totals


def decode_cutoffs(rule, maximum):
    import base64,zlib
    n=len(maximum)
    if isinstance(rule,dict) and set(rule)=={"repeat","count"}:
        if type(rule["repeat"]) not in (int,float) or type(rule["count"]) is not int or rule["count"]!=n:
            raise ValueError("Invalid common product cutoff")
        values=np.full(n,rule["repeat"],dtype=float)
    elif isinstance(rule,dict) and set(rule)=={"f64le_zlib","count"}:
        if type(rule["count"]) is not int or rule["count"]!=n or not isinstance(rule["f64le_zlib"],str) or len(rule["f64le_zlib"])>12*n+512:
            raise ValueError("Invalid packed product cutoff")
        stream=zlib.decompressobj()
        raw=stream.decompress(base64.b64decode(rule["f64le_zlib"],validate=True),8*n+1)
        if len(raw)!=8*n or not stream.eof or stream.unused_data or stream.unconsumed_tail:
            raise ValueError("Product cutoff payload length differs from the itinerary count")
        values=np.frombuffer(raw,dtype="<f8")
    elif isinstance(rule,list) and len(rule)==n and all(type(v) in (int,float) for v in rule):
        values=np.asarray(rule,dtype=float)
    else:
        raise ValueError("Expected a product-specific fare cutoff for each itinerary")
    if not np.isfinite(values).all() or np.any(values<0) or np.any(values>maximum):
        raise ValueError("Fare cutoff outside its itinerary support")
    return values


def pack_network_cutoffs(values):
    import base64,zlib
    return {"count":len(values),"f64le_zlib":base64.b64encode(zlib.compress(np.asarray(values,dtype="<f8").tobytes(),6)).decode("ascii")}


def evaluate_network(data, rules):
    weights,maximum,denominator=network_law(data)
    if not isinstance(rules,list) or len(rules)!=2:
        raise ValueError("Expected one terminal and one first-stage policy")
    final,first=[decode_cutoffs(rule,top) for rule,top in zip(rules,maximum)]
    final_gain=(weights[0]/denominator)*0.5*(maximum[0]-final)*(1+final/maximum[0])
    accept=(weights[1]/denominator)*(1-first/maximum[1])
    available=1-conflict_sums(accept)
    if np.any(available < -1e-10):
        raise ValueError("Negative terminal availability")
    first_gain=(weights[1]/denominator)*0.5*(maximum[1]-first)*(1+first/maximum[1])
    return float(first_gain.sum()+available@final_gain),float(final_gain.sum())


def network_policy_check(data,result):
    values=result["variables"]
    if values.get("apply_only_when_all_itinerary_legs_available") is not True:
        raise ValueError("Every accepted request must have a seat on each of its legs")
    objective,terminal=evaluate_network(data,values["product_acceptance_cutoffs"])
    if "initial_terminal_value" in values and not math.isclose(values["initial_terminal_value"],terminal,rel_tol=0,abs_tol=1e-8):
        raise ValueError("Terminal value disagrees with the conditional fare integrations")
    claimed=result.get("objective_value")
    if claimed is not None and (type(claimed) not in (int,float) or not math.isfinite(claimed) or abs(claimed-objective)>1e-7):
        raise ValueError("Expected revenue differs from the submitted policy")
    weights,maximum,denominator=network_law(data)
    terminal_gain=weights[0]*maximum[0]/(2*denominator)
    loss=conflict_sums(terminal_gain)
    upper=float(terminal_gain.sum()+(weights[1]/denominator)@(0.5*np.maximum(maximum[1]-loss,0)**2/maximum[1]))
    if str(result.get("status","feasible")).upper()=="OPTIMAL" and not math.isclose(upper,objective,rel_tol=0,abs_tol=1e-7):
        raise ValueError("Claim of optimality disagrees with backward induction")
    return dict(objective=objective,upper_bound=upper,physical_capacity_rows=data["m"],
                positive_probability_itineraries=data["n"])


def network_qp(weights,maximum,denominator,limit):
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    n=len(maximum[0]); index=np.arange(n,dtype=np.int32)
    # x is the first-stage acceptance probability conditional on an arrival. z
    # measures terminal unavailability in units of 1/denominator. h is the
    # probability mass consumed on the common hub, in the same units.
    right=(index+1)%n;left=(index-1)%n;even=index[::2];odd=index[1::2]
    rows=np.concatenate([index,index,index,odd,even,np.full(len(even)+1,n,dtype=np.int32)])
    cols=np.concatenate([n+index,left,right,odd,np.full(len(even),2*n,dtype=np.int32),even,[2*n]])
    coefficients=np.concatenate([np.ones(n),-weights[1,left],-weights[1,right],-weights[1,odd],
        -np.ones(len(even)),-weights[1,even],[1.0]])
    matrix=coo_matrix((coefficients,(rows,cols)),shape=(n+1,2*n+1)).tocsr()
    del rows,cols,coefficients
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("two_stage_network_booking",env=env) as model:
            model.Params.Threads=2;model.Params.TimeLimit=max(.01,limit)
            model.Params.Presolve=2
            x=model.addMVar(2*n+1,lb=0,ub=np.r_[np.ones(n),np.full(n+1,denominator)])
            model.addMConstr(matrix,x,"=",np.zeros(n+1))
            del matrix
            # Analytic continuation after a product sale is the sum of the
            # expected terminal revenues on the surviving itineraries.
            terminal=weights[0]*maximum[0]/(2*denominator)
            linear=np.r_[weights[1]*maximum[1],-terminal,0.0]
            from scipy.sparse import diags
            quadratic=diags(-0.5*weights[1]*maximum[1],format="csr")
            model.setMObjective(quadratic,linear,0.0,x[:n],x[:n],x,gp.GRB.MAXIMIZE)
            del quadratic
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:
                raise RuntimeError(f"Network QP returned Gurobi status {model.Status}")
            objective=float(terminal.sum()+model.ObjVal/denominator)
            return dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=int(model.NumNZs),
                        quadratic_nonzeros=model.NumQNZs,seconds=model.Runtime,status=int(model.Status),
                        expected_revenue=objective)


def solve_network_booking(data,limit,validate=False):
    start=time.monotonic()
    weights,maximum,denominator=network_law(data)
    terminal=weights[0]*maximum[0]/(2*denominator)
    marginal=conflict_sums(terminal)
    first=np.minimum(marginal,maximum[1])
    rules=[{"repeat":0.0,"count":data["n"]},pack_network_cutoffs(first)]
    objective=float(terminal.sum()+(weights[1]/denominator)@(0.5*(maximum[1]-first)**2/maximum[1]))
    output=dict(status="OPTIMAL",instance_id=data["metadata"]["instance_id"],objective_value=objective,
                variables=dict(product_acceptance_cutoffs=rules,apply_only_when_all_itinerary_legs_available=True,
                               initial_terminal_value=float(terminal.sum())),mip_gap=0.,error=None)
    if not validate:
        native=network_qp(weights,maximum,denominator,max(.01,limit-(time.monotonic()-start)-3))
        if abs(native["expected_revenue"]-objective)>1e-6:
            raise ValueError("Native QP and exact network Bellman optimum disagree")
        output["solver_metadata"]={"network_qp":native}
    network_policy_check(data,output)
    output["runtime_seconds"]=time.monotonic()-start
    return output
