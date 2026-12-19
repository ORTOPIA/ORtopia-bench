"""Independent checks of the finite extensive form for paper 6, without Gurobi."""
import math
from collections import defaultdict

from row_values import equation, interval, paper06_line, paper06_storage


def check_rows(data, witness, tolerance=1e-6):
    """Numerically keyed networks, all listed children and one state per node-period."""
    families=("balance","ac_limits_and_drop","ramp_and_generation","storage_and_efficiency",
              "state_inheritance","outage_and_recovery","probability_and_terminal_cost")
    rows={name:{} for name in families}

    def record(family, key, residual):
        if not math.isfinite(residual):
            raise ValueError(f"Nonfinite residual at {key}")
        if key in rows[family]:
            raise ValueError(f"Duplicate {family} row {key}")
        rows[family][key]=(max(0.0,residual),tolerance)

    horizon,delays=data["T"],data["tau"]
    if type(horizon) is not int or horizon<1 or any(type(v) is not int or v<0 for v in delays.values()):
        raise ValueError("Invalid disruption horizon or recovery duration")
    waits,events=data["wait"],data["events"]
    for name,probs in (("wait",waits),("scenario",{e:v["prob"] for e,v in events.items()})):
        record("probability_and_terminal_cost","probability:"+name,abs(sum(probs.values())-1))
        for key,p in probs.items():
            record("probability_and_terminal_cost",f"{name}:{key}:range",interval(p,0.0,1.0))
    if any(type(d) is not int or d<=0 for d in waits):
        raise ValueError("Waiting time must be a positive number of periods")
    investment=witness["u"]
    if set(investment)!=set(data["battery"]):
        raise ValueError("Investment input does not cover the batteries")
    investment_cost=0.0
    for b,datum in data["battery"].items():
        record("storage_and_efficiency","root:capacity:"+str(b),interval(investment[b],0,datum["u_max"]))
        investment_cost+=datum["u_cost"]*investment[b]
    nodes=witness["nodes"]
    children=defaultdict(dict)
    roots=[]
    for i,h in nodes.items():
        if h["parent"] is None:
            roots.append(i)
        else:
            if h["parent"] not in nodes or (h["start"],h["event"]) in children[h["parent"]]:
                raise ValueError("Missing parent or duplicate history child")
            children[h["parent"]][h["start"],h["event"]]=i
    if len(roots)!=1:
        raise ValueError("Expected exactly one root")
    root=roots[0]
    if nodes[root]["start"]!=1 or nodes[root]["event"] is not None:
        raise ValueError("Invalid root state")
    order=sorted(nodes,key=lambda h:nodes[h]["start"])
    costs={}
    reach={root:1.0}
    occupancies=defaultdict(float)
    total=investment_cost
    for i in order:
        h=nodes[i];start=h["start"];event=h["event"]
        if i not in reach:
            raise ValueError("Orphan or nonchronological history")
        recovery=0 if i==root else delays[event]
        expected={(start+recovery+d,e) for d in waits if start+recovery+d<=horizon
                  for e in events}
        if expected!=children[i].keys():
            raise ValueError("Missing or extraneous in-horizon child at "+str(i))
        for (date,e),child in children[i].items():
            reach[child]=reach[i]*waits[date-start-recovery]*events[e]["prob"]
        states=h["states"]
        if set(states)!=set(range(start,horizon+1)):
            raise ValueError("Incomplete operating horizon at "+str(i))
        previous=nodes[h["parent"]]["states"][start-1] if i!=root else None
        entering=previous
        if i!=root:
            if "entering_p" in h:
                if set(h["entering_p"])!=set(data["generator"]):
                    raise ValueError("Incomplete child entering generation")
                for g,p in h["entering_p"].items():
                    record("state_inheritance",f"{i}:{g}:p",equation(p,entering["gen"][g][0]))
            if "entering_w" in h:
                if set(h["entering_w"])!=set(data["battery"]):
                    raise ValueError("Incomplete child entering inventory")
                for b,w in h["entering_w"].items():
                    record("state_inheritance",f"{i}:{b}:w",equation(w,entering["bat"][b][0]))
            if "u" in h:
                if set(h["u"])!=set(investment):
                    raise ValueError("Incomplete child investment")
                for b,u in h["u"].items():
                    record("state_inheritance",f"{i}:{b}:investment",equation(u,investment[b]))
        for t in range(start,horizon+1):
            state=states[t]
            if any(set(state[k])!=set(data[types]) for k,types in
                   (("gen","generator"),("bat","battery"),("flow","line"),("voltage","bus"),("mismatch","bus"))):
                raise ValueError("Missing device, bus or flow in a witness state")
            group=f"{i}:{t}:"
            net={b:[0.0,0.0] for b in data["bus"]}
            active_fault=events[event]["failure"] if i!=root and t<=start+recovery else None
            cost=0.0
            for g,gd in data["generator"].items():
                pg,qg=state["gen"][g]
                failed=active_fault==("generator",g)
                key=group+str(g)
                avail=int(not failed)
                record("ramp_and_generation",key+":p",interval(pg,avail*gd["pmin"],avail*gd["pmax"]))
                record("ramp_and_generation",key+":q",interval(qg,avail*gd["qmin"],avail*gd["qmax"]))
                if previous:
                    family="state_inheritance" if i!=root and t==start else "ramp_and_generation"
                    record(family,key+":ramp",interval(pg-previous["gen"][g][0],
                           gd["rdown"]-failed*data["M"],gd["rup"]+failed*data["M"]))
                if failed:
                    record("outage_and_recovery",key+":tripped-generator",max(abs(pg),abs(qg)))
                net[gd["bus"]][0]+=pg
                net[gd["bus"]][1]+=qg
                cost+=gd["c1"]*pg+gd["c2"]*pg*pg
            for b,bd in data["battery"].items():
                w,y,zp,zq=state["bat"][b]
                previous_w=previous["bat"][b][0] if previous else bd["initial"]
                link,cone,cap,pieces=paper06_storage(w,previous_w,y,data["dt"][t],zp,zq,
                                                   investment[b],bd["energy_max"],bd["pieces"])
                key=group+str(b)
                record("state_inheritance" if i!=root and t==start else "storage_and_efficiency",key+":inventory",link)
                record("storage_and_efficiency",key+":cone",cone)
                record("storage_and_efficiency",key+":capacity",cap)
                for j,v in enumerate(pieces):
                    record("storage_and_efficiency",f"{key}:piece:{j}",v)
                net[bd["bus"]][0]+=zp
                net[bd["bus"]][1]+=zq
            for e,ed in data["line"].items():
                p,q=state["flow"][e];o,d=ed["ends"]
                failed=active_fault==("line",e)
                cone,drop=paper06_line(state["voltage"][o],state["voltage"][d],p,q,ed["r"],ed["x"],ed["rate"],failed,data["M"])
                key=group+str(e)
                record("ac_limits_and_drop",key+":rating",cone)
                record("ac_limits_and_drop",key+":voltage-drop",drop)
                if failed:
                    record("outage_and_recovery",key+":tripped-line",max(abs(p),abs(q)))
                net[o][0]-=p; net[d][0]+=p
                net[o][1]-=q; net[d][1]+=q
            for b,bd in data["bus"].items():
                key=group+str(b)
                record("ac_limits_and_drop",key+":voltage-bounds",interval(state["voltage"][b],*bd["v"]))
                loss=state["mismatch"][b]
                record("balance",key+":loss-domain",max(0.0,-min(loss)))
                cost+=data["penalty"]*sum(loss)
                for axis in range(2):
                    record("balance",key+str(axis),abs(net[b][axis]-bd["demand"][t][axis]+loss[2*axis]-loss[2*axis+1]))
            costs[i,t]=cost
            weight=reach[i]*sum(pd for delta,pd in waits.items() if start+recovery+delta>t)
            occupancies[t]+=weight
            total+=weight*cost
            previous=state
    future={}
    for i in reversed(order):
        start=nodes[i]["start"]
        rec=0 if i==root else delays[nodes[i]["event"]]
        value=0.0
        for d,p in waits.items():
            if p==0:
                continue
            nxt=start+rec+d
            next_value=0.0 if nxt>horizon else sum(v["prob"]*future[children[i][nxt,e]]
                            for e,v in events.items() if v["prob"]>0)
            value+=p*(sum(costs[i,t] for t in range(start,min(nxt,horizon+1)))+next_value)
        future[i]=value
    for t,p in occupancies.items():
        record("probability_and_terminal_cost",f"occupancy:{t}",abs(p-1))
    record("probability_and_terminal_cost","Bellman objective",equation(investment_cost+future[root],total))
    if "objective" in witness:
        record("probability_and_terminal_cost","reported objective",equation(witness["objective"],total))
    return rows
