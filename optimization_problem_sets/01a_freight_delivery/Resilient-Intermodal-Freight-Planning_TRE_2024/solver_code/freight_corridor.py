"""Validate and store the original order, vehicle, mode and incident equations."""

def freight_encode(values):
    import base64, zlib
    import numpy as np
    values = np.ascontiguousarray(values, dtype="<f8")
    return {"encoding": "zlib-f64le", "shape": list(values.shape),
            "data": base64.b64encode(zlib.compress(values.tobytes(), 6)).decode("ascii")}


def freight_array(values, shape):
    import base64, math, zlib
    import numpy as np
    if isinstance(values,dict):
        if (set(values) != {"encoding","shape","data"} or values["encoding"] != "zlib-f64le"
                or values["shape"] != list(shape) or not isinstance(values["data"],str)):
            raise ValueError("Invalid packed freight field or axis")
        size=8*math.prod(shape)
        stream=zlib.decompressobj()
        raw=stream.decompress(base64.b64decode(values["data"],validate=True),size+1)
        if len(raw)!=size or not stream.eof or stream.unused_data:
            raise ValueError("Incomplete or oversized packed freight matrix")
        arr=np.frombuffer(raw,dtype="<f8").reshape(shape)
    else:
        arr=np.asarray(values)
        if arr.dtype.kind not in "iuf" or arr.shape!=shape:raise ValueError("Incorrect freight array or shape")
        arr=arr.astype(float,copy=False)
    if not np.isfinite(arr).all():raise ValueError("Nonfinite freight quantity")
    return arr


def freight_axes(data):
    import numpy as np
    from scipy.sparse import csr_matrix
    d=data["completed_model"];nodes=d["nodes"];arcs=d["arcs"];orders=d["orders"]
    n,e,k=len(nodes),len(arcs),len(orders)
    ids={name:i for i,name in enumerate(nodes)}
    if len(ids)!=n:raise ValueError("Duplicate terminal")
    arr=lambda records,field:np.array([record[field] for record in records],float)
    term=lambda records,field:np.array([ids[record[field]] for record in records],int)
    a,b=term(arcs,"origin"),term(arcs,"destination")
    modes=sorted({edge["mode"] for edge in arcs});mode=np.array([modes.index(edge["mode"]) for edge in arcs])
    def incidence(selected):
        edges=np.flatnonzero(selected)
        return csr_matrix((np.r_[np.ones(len(edges)),-np.ones(len(edges))],(np.r_[edges,edges],np.r_[a[edges],b[edges]])),shape=(e,n))
    index=dict(k=k,e=e,n=n,a=a,b=b,from_node=term(orders,"origin"),to_node=term(orders,"destination"),
               q=arr(orders,"quantity"),due=arr(orders,"due"),cap=arr(arcs,"capacity"),v=arr(arcs,"vehicle_capacity"),
               duration=arr(arcs,"time"),fixed=arr(arcs,"fixed_cost")+arr(arcs,"road_vehicle_externality")*arr(arcs,"distance"),
               price=arr(arcs,"variable_cost")+arr(arcs,"distance")*(d["carbon_price"]*arr(arcs,"emission")+arr(arcs,"social_per_unit")),
               batch_price=arr(arcs,"consolidation_cost")+d["carbon_price"]*arr(arcs,"consolidation_emission"),
               mode_incidence=[incidence(mode==m) for m in range(len(modes))],incidence=incidence(np.ones(e,bool)))
    if np.any(index["q"]<=0) or np.any(index["v"]<=0):raise ValueError("Nonpositive shipment or vehicle size")
    return index


def freight_actions(actions,e):
    import numpy as np
    if not isinstance(actions,dict):raise ValueError("Missing action set")
    out=np.zeros(e,bool)
    for key,val in actions.items():
        j=int(key)
        if (str(j)!=str(key) or isinstance(key,bool) or not 0<=j<e or out[j]
                or isinstance(val,bool) or not isinstance(val,(int,float)) or val!=0):
            raise ValueError("Invalid arc or option identifier")
        out[j]=True
    return out


def freight_matrices(plan,ax,data):
    import numpy as np
    k,e,n=ax["k"],ax["e"],ax["n"]
    def matrix(raw,shape,kind):
        if isinstance(raw,dict) or not isinstance(raw,list) or (raw and not isinstance(raw[0],dict)):
            return freight_array(raw,shape)
        values=np.zeros(shape);seen=set()
        for rec in raw:
            a=rec["order"];b=rec["arc"] if kind=="flows" else nodes[rec["node"]]
            if type(a) is not int or type(b) is not int or not 0<=a<shape[0] or not 0<=b<shape[1] or (a,b) in seen:
                raise ValueError("Freight sparse coordinate or duplicate")
            amt=rec["quantity"]
            if isinstance(amt,bool) or not isinstance(amt,(float,int)) or not np.isfinite(amt):raise ValueError("Invalid freight entry")
            seen.add((a,b));values[a,b]=amt
        return values
    nodes={name:i for i,name in enumerate(data["completed_model"]["nodes"])}
    return matrix(plan["flows"],(k,e),"flows"),matrix(plan["transfers"],(k,n),"transfers")


def freight_measures(data,ax,s,gamma,x,transfers,vehicles,lost,arr,delay):
    import numpy as np
    d=data["completed_model"];case=d["scenarios"][s];e=ax["e"]
    reduction=np.zeros(e);disruption_delay=np.zeros(e)
    for key,v in case["reduction"].items():reduction[int(key)]=v
    for key,v in case["delay"].items():disruption_delay[int(key)]=v
    travel=ax["duration"]*(1+disruption_delay*(1-.7*gamma))
    used=x>0;yk=np.ceil(x/ax["v"])
    transfer_charge=d["transfer_cost"]+d["carbon_price"]*d["transfer_emission"]
    individual=yk.sum(0);consolidation=individual-vehicles
    minimum_arrival=used@travel+2*gamma.sum()+d["transfer_time"]*transfers.sum(1)
    cost=(x.sum(0)@ax["price"]+consolidation@ax["batch_price"]+transfer_charge*transfers.sum()+
          d["lost_cost"]*np.sum(lost)+d["delay_cost"]*np.sum(delay)+5000*gamma.sum())
    return reduction,yk,used,consolidation,minimum_arrival,float(cost)


def freight_check(data,candidate):
    import math,zlib,binascii
    import numpy as np
    try:
        ax=freight_axes(data);k,e,n=ax["k"],ax["e"],ax["n"]
        d=data["completed_model"];sc=d["scenarios"];S=len(sc)
        form=candidate.get("freight_plan",candidate)
        prep=freight_actions(form["preparedness"],e)
        fleet=freight_array(form["fleet"],(e,));first=20000*prep.sum()+ax["fixed"]@fleet
        peak={};rows={};cols={"shared_first_stage_fleet":e,"preparation":e}
        def check(name,res,count=None):
            vals=np.asarray(res);v=float(np.max(vals,initial=0.))
            peak[name]=max(peak.get(name,0.),v)
            rows[name]=rows.get(name,0)+(vals.size if count is None else count)
        def integer(name,a):check(name,np.maximum(-a,np.abs(a-np.rint(a))),0)
        def close(name,actual,expected):
            value=float(actual)
            if not math.isfinite(value):raise ValueError("Nonfinite reported cost")
            check(name,abs(value-expected)/max(1,abs(expected)),0)
        integer("fleet domain",fleet)
        close("first stage reported",form["first_stage_cost"],first)
        total=float(first)
        plans=form.get("scenarios",form.get("scenario_solutions"))
        if not isinstance(plans,list) or len(plans)!=S or {p["scenario"] for p in plans}!=set(range(S)):
            raise ValueError("Incomplete scenarios")
        for p in plans:
            s=p["scenario"]
            if type(s) is not int:raise ValueError("Invalid scenario identifier")
            gamma=freight_actions(p["recovery"],e)
            if s==0:check("normal scenario recovery",gamma)
            x,tr=freight_matrices(p,ax,data);v,con=(freight_array(p[name],(e,)) for name in ("vehicles","consolidation"))
            loss,arr,dl=(freight_array(p[name],(k,)) for name in ("lost","arrival_times","delays"))
            red,yk,z,con_min,min_arr,cost=freight_measures(data,ax,s,gamma,x,tr,v,loss,arr,dl)
            if "order_vehicle_counts" in p:
                explicit=freight_array(p["order_vehicle_counts"],(k,e))
                con_actual=explicit.sum(0)-v
                cost+=(con_actual-con_min)@ax["batch_price"]
                yk=explicit
            else:con_actual=con_min
            for name,length in (("flow",x.size),("used arc",z.size),("order vehicles",yk.size),
                     ("transfers",k*(n-1)),("incident recovery",e),("incident fleets",v.size),
                     ("consolidation",con.size),("lost",loss.size),("arrival",arr.size),("delay",dl.size)):
                cols[name]=cols.get(name,0)+length
            integer("scenario fleet domain",v);integer("consolidation domain",con);integer("transfer domain",tr);integer("order vehicle domain",yk)
            check("flow nonnegative",-x,0)
            check("lost demand domain",np.maximum(-loss,loss-ax["q"]),0)
            check("time domains",np.maximum(-arr,-dl),0)
            check("fleet shared across incidents",v-fleet)
            check("physical arc capacity",x.sum(0)-(1-red+.2*prep+.5*gamma)*ax["cap"])
            check("vehicle arc capacity",x.sum(0)-ax["v"]*v)
            check("per-order vehicle capacity",x-ax["v"]*yk)
            check("used arc lower",z-x)
            check("used arc upper",x-ax["q"][:,None]*z)
            check("consolidation equality",abs(con-con_actual))
            reach=x@ax["incidence"]
            source=ax["from_node"];destination=ax["to_node"];order=np.arange(k)
            reach[order,source]-=ax["q"]-loss;reach[order,destination]+=ax["q"]-loss
            check("terminal flow balance",abs(reach))
            check("destination transfer omission",abs(tr[order,destination]),0)
            for modal_incidence in ax["mode_incidence"]:
                mode_balance=-(x@modal_incidence)-tr
                mode_balance[order,destination]=0
                check("mode change",mode_balance,k*(n-1))
            check("arrival including all recovery times",min_arr-arr);check("lateness",arr-ax["due"]-dl)
            budget=20000*prep.sum()+5000*gamma.sum()-1000*(prep&gamma).sum()
            check("shared action budget",budget-d["budget"])
            close("budget reported",p["budget_used"],budget)
            close("incident probability",p["probability"],sc[s]["probability"])
            close("incident recourse reported",p["objective_recourse"],cost)
            total+=sc[s]["probability"]*cost
        close("reported overall objective",candidate.get("objective",candidate.get("objective_value")),total)
        highest=max(peak.values(),default=0.)
        return dict(passed=bool(highest<=1e-6),method="all_original_multimodal_order_flows_transfers_fleets_and_incident_budgets",
                    max_violation=highest,violated={k:v for k,v in peak.items() if v>1e-6},recomputed_objective=total,
                    actual_counts=dict(variables=sum(cols.values()),constraints=sum(rows.values()),columns=cols,rows=rows))
    except (TypeError,KeyError,IndexError,ValueError,OverflowError,zlib.error,binascii.Error) as error:
        return dict(passed=False,method="all_original_multimodal_order_flows_transfers_fleets_and_incident_budgets",error=str(error))


def freight_policy(data,ax,flow_by_scenario,recovery,preparation):
    """Lift a freight routing policy to the same minimal auxiliaries as the source solver."""
    import numpy as np
    d=data["completed_model"];k,e,n=ax["k"],ax["e"],ax["n"]
    fleet=np.zeros(e,dtype=int);scenarios=[];order=np.arange(k)
    for s,x in enumerate(flow_by_scenario):
        gamma=freight_actions(recovery[s],e)
        v=np.ceil(x.sum(0)/ax["v"]).astype(int);fleet=np.maximum(fleet,v)
        loss=ax["q"]-(x@ax["incidence"])[order,ax["from_node"]]
        tr=np.zeros((k,n))
        for mode in ax["mode_incidence"]:np.maximum(tr,-(x@mode),out=tr)
        tr[order,ax["to_node"]]=0
        blank=np.zeros(k)
        _,_,_,con,arr,cost=freight_measures(data,ax,s,gamma,x,tr,v,loss,blank,blank)
        delay=np.maximum(0,arr-ax["due"]);cost+=d["delay_cost"]*delay.sum()
        beta=freight_actions(preparation,e)
        budget=20000*beta.sum()+5000*gamma.sum()-1000*(beta&gamma).sum()
        extra=dict(scenario=s,probability=d["scenarios"][s]["probability"],objective_recourse=float(cost),budget_used=int(budget),
                   recovery={str(key):val for key,val in recovery[s].items()},flows=freight_encode(x),transfers=freight_encode(tr),
                   vehicles=v.tolist(),consolidation=con.tolist(),lost=loss.tolist(),arrival_times=arr.tolist(),delays=delay.tolist())
        scenarios.append(extra)
    first=float(fleet@ax["fixed"]+20000*len(preparation))
    form=dict(preparedness={str(key):v for key,v in preparation.items()},fleet=fleet.tolist(),first_stage_cost=first,scenarios=scenarios)
    return dict(freight_plan=form,objective=first+sum(p["probability"]*p["objective_recourse"] for p in scenarios))


def freight_cost_bound(data,ax):
    """Nonnegative shared-fleet, transfer, consolidation, response and delay costs can be relaxed."""
    import numpy as np
    d=data["completed_model"];n=ax["n"];dest=ax["to_node"]
    if not np.all(dest==n-1) or not np.all(ax["a"]<ax["b"]):
        raise ValueError("Expected the original acyclic corridor ending at its last terminal")
    edges=[[] for j in range(n)]
    for u,v,c in zip(ax["a"],ax["b"],ax["price"]):edges[u].append((v,c))
    travel=np.full(n,np.inf);travel[-1]=0
    for j in range(n-2,-1,-1):travel[j]=min((travel[v]+c for v,c in edges[j]),default=np.inf)
    unit=travel[ax["from_node"]]
    return float(ax["q"]@np.minimum(unit,d["lost_cost"])),unit>d["lost_cost"]


def freight_select_orders(data,ax,flows,recover,preparation):
    """Admit the source's complete order routes only when their shared marginal cost is covered."""
    import numpy as np
    d=data["completed_model"];K,E=ax["k"],ax["e"];S=len(flows)
    probs=np.array([s["probability"] for s in d["scenarios"]])
    pre=freight_actions(preparation,E)
    quantities=np.stack(flows);unit_vehicles=np.ceil(quantities/ax["v"])
    cap=np.zeros((S,E));increment=np.zeros((S,K))
    for s,x in enumerate(flows):
        gamma=freight_actions(recover[s],E);sc=d["scenarios"][s]
        red=np.array([sc["reduction"].get(str(j),0.) for j in range(E)])
        cap[s]=(1-red+.2*pre+.5*gamma)*ax["cap"]
        tr=np.zeros((K,ax["n"]))
        for mode in ax["mode_incidence"]:np.maximum(tr,-(x@mode),out=tr)
        tr[np.arange(K),ax["to_node"]]=0
        served=(x@ax["incidence"])[np.arange(K),ax["from_node"]]
        delay_incident=np.array([sc["delay"].get(str(j),0.) for j in range(E)])
        times=(1+delay_incident*(1-.7*gamma))*ax["duration"]
        arr=(x>0)@times+2*gamma.sum()+d["transfer_time"]*tr.sum(1)
        idle_delay=np.maximum(0.,2*gamma.sum()-ax["due"])
        increment[s]=(x@ax["price"]+(d["transfer_cost"]+d["carbon_price"]*d["transfer_emission"])*tr.sum(1)
                     -d["lost_cost"]*served+d["delay_cost"]*(np.maximum(0.,arr-ax["due"])-idle_delay))
    totals=np.zeros((S,E));vehicles=np.zeros_like(totals);fleet=np.zeros(E)
    accepted=np.zeros(K,bool)
    for k in np.argsort(probs@increment,kind="stable"):
        next_load=totals+quantities[:,k,:]
        if np.any(next_load>cap+1.e-8):continue
        next_vehicle=np.ceil(next_load/ax["v"])
        next_fleet=next_vehicle.max(0)
        con_change=unit_vehicles[:,k,:]-(next_vehicle-vehicles)
        cost=(next_fleet-fleet)@ax["fixed"]+probs@(increment[:,k]+con_change@ax["batch_price"])
        if cost < -1.e-7:
            accepted[k]=True
            totals,vehicles,fleet=next_load,next_vehicle,next_fleet
    return freight_policy(data,ax,[x*accepted[:,None] for x in flows],recover,preparation)


def freight_improve(data,raw,started):
    import time
    import numpy as np
    ax=freight_axes(data);sc=raw["scenario_solutions"];out=[];recovery=[]
    for plan in sc:
        out.append(freight_matrices(plan,ax,data)[0]);recovery.append(plan["recovery"])
    baseline=freight_policy(data,ax,out,recovery,raw["preparedness"])
    if abs(baseline["objective"]-raw["objective"])>1e-7*max(1.,abs(raw["objective"])):
        raise ValueError("Sparse policy disagrees with the source routing objective")
    bound,drop=freight_cost_bound(data,ax)
    # If every route's freight charge already exceeds the lost-sales penalty,
    # remove that order from the constructed routes. This releases capacity.
    # Save the complete original heuristic's cost for reproducibility.
    for matrix in out:matrix[drop]=0
    pruned=freight_policy(data,ax,out,recovery,raw["preparedness"])
    choices=[("source residual-capacity routing",baseline),("remove dominated long hauls",pruned)]
    choices.append(("admit economical source routes on the shared fleet",freight_select_orders(data,ax,out,recovery,raw["preparedness"])))
    if any(recovery):
        stand_down=freight_policy(data,ax,out,[{} for _ in sc],raw["preparedness"])
        if freight_check(data,stand_down)["passed"]:choices.append(("release unnecessary incident recoveries",stand_down))
        choices.append(("admit economical source routes without incident recovery",freight_select_orders(data,ax,out,[{} for _ in sc],raw["preparedness"])))
    for matrix in out:matrix.fill(0.)
    choices.append(("full lost-sales alternative",freight_policy(data,ax,out,[{} for _ in sc],{})))
    name,answer=min(choices,key=lambda x:x[1]["objective"])
    checked=freight_check(data,answer)
    if not checked["passed"] or bound>answer["objective"]+1e-5:raise ValueError(("Invalid freight policy or bound",checked,bound))
    upper=answer["objective"];gap=(upper-bound)/max(1e-12,abs(upper))
    answer.update(status="feasible_not_proven_optimal",objective_value=upper,best_bound=bound,mip_gap=gap,
                 validation=checked,solver_metadata=dict(raw_status="source_constructive_incumbent",runtime_seconds=time.monotonic()-started,
                 actual_counts=checked["actual_counts"],method="Original residual-capacity shortest-path heuristic and complete source feasibility replay",
                 source_heuristic_objective=float(raw["objective"]),retained_policy=name,
                 policies={key:float(value["objective"]) for key,value in choices},dominated_orders=int(drop.sum()),
                 lower_bound="Each shipped unit pays at least its cheapest physical path, or the lost-sales charge if unserved. Other objective terms are nonnegative."))
    return answer
