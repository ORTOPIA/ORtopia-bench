
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize
from strict_periods import optimize_open_model

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


def solve(data):
    if data.get("coupled_region_fleet"):
        from paired_ev import solve_ev
        return solve_ev(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    V=unique(data["customers"],"customers");F=unique(data["charging_copies"],"charging_copies",False)
    W=unique(data["vehicles"],"vehicles");o,e="__start","__end";N=[o]+V+F+[e]
    if len(set(N))!=len(N):raise ValueError("Distinct customer, copy and depot identifiers required")
    A=[tuple(map(str,v)) for v in data["arcs"]]
    if len(set(A))!=len(A) or any(i not in N or j not in N or i==j or j==o or i==e for i,j in A):raise ValueError("Invalid arcs")
    if (o,e) not in A:raise ValueError("Idle arc required")
    breaks=[number(t,"period_breaks",0) for t in data["period_breaks"]];H=range(len(breaks)-1)
    if len(breaks)<2 or breaks[0]!=0 or any(b<=a for a,b in zip(breaks,breaks[1:])):raise ValueError("Invalid period partition")
    service={i:number(data["node"][i]["service_time"],"service_time",0) for i in N}
    demand={i:number(data["node"][i]["demand"],"demand",0) for i in N}
    if any(demand[i] or service[i] for i in [o]+F+[e]):raise ValueError("Noncustomer demand and service time must be zero")
    power={i:number(data["node"][i]["charge_power"],"charge_power",0) for i in N}
    setup=number(data["charge_setup"],"charge_setup",0)
    vals={}
    for h in H:
        for i,j in A:
            r=data["period"][str(h)][i][j]
            vals[h,i,j]=tuple(number(r[k],k,0) for k in ("time","energy","distance"))
            if (i,j)==(o,e) and any(vals[h,i,j]):raise ValueError("Idle arc attributes must be zero")
    model=gp.Model("P0160_complete_energy_model");model.Params.OutputFlag=0
    slack=model.addVar(lb=0,ub=1,name="open_period_slack")
    x={};states={};energies=[];intervals={};checks=[]
    for v in W:
        cfg=data["vehicle"][v]
        dep=number(cfg["departure"],"departure",0);latest=number(cfg["return_deadline"],"return_deadline",dep)
        charge_deadline=number(cfg["charge_deadline"],"charge_deadline",latest)
        if breaks[-1]<latest:raise ValueError("Time periods must cover return deadline")
        blo=number(cfg["battery_min"],"battery_min",0);bhi=number(cfg["battery_max"],"battery_max",blo)
        ini=number(cfg["battery_initial"],"battery_initial",blo);target=number(cfg["battery_terminal"],"battery_terminal",blo)
        if max(ini,target)>bhi:raise ValueError("Initial/terminal energy exceeds capacity")
        cap=number(cfg["capacity"],"capacity",0);pc=number(cfg["charge_power"],"vehicle charge_power",0)
        T=model.addVars(N,lb=0,ub=latest,name=f"T[{v}]")
        B=model.addVars(N,lb=blo,ub=bhi,name=f"B[{v}]")
        Q=model.addVars(N,lb=0,ub=cap,name=f"Q[{v}]")
        dist=model.addVars(N,lb=0,name=f"D[{v}]")
        E=model.addVars(N[:-1],lb=0,name=f"E[{v}]")
        C=model.addVars(N[:-1],vtype=GRB.BINARY,name=f"C[{v}]")
        for i,j in A:x[v,i,j]=model.addVar(vtype=GRB.BINARY,name=f"x[{v},{i},{j}]")
        model.addGenConstrIndicator(x[v,o,e],True,E[o]==0)
        model.addGenConstrIndicator(x[v,o,e],True,C[o]==0)
        fuel=model.addVars(A,lb=0,ub=bhi-blo,name=f"b[{v}]")
        flow=model.addVars(A,lb=0,name=f"connectivity[{v}]")
        period=model.addVars(N[:-1],list(H),vtype=GRB.BINARY,name=f"period[{v}]")
        visit={i:gp.quicksum(x[v,i,j] for ii,j in A if ii==i) for i in N[:-1]}
        model.addConstr(visit[o]==1);model.addConstr(gp.quicksum(x[v,i,e] for i,j in A if j==e)==1)
        for i in V+F:
            model.addConstr(visit[i]==gp.quicksum(x[v,j,i] for j,jj in A if jj==i));model.addConstr(visit[i]<=1)
            model.addConstr(gp.quicksum(flow[j,i] for j,jj in A if jj==i)-gp.quicksum(flow[i,j] for ii,j in A if ii==i)==visit[i])
        travel=[];predicted=[];ptime={}
        for i in N[:-1]:
            ptime[i]=min(pc,power[i])
            model.addConstr(C[i]<=visit[i]);model.addConstr(period.sum(i,"*")==visit[i])
            if ptime[i]==0:model.addConstr(C[i]==0);model.addConstr(E[i]==0)
            else:
                model.addGenConstrIndicator(C[i],False,E[i]==0)
                model.addGenConstrIndicator(C[i],True,E[i]<=bhi-B[i])
            for h in H:
                model.addGenConstrIndicator(period[i,h],True,T[i]>=breaks[h])
                model.addGenConstrIndicator(period[i,h],True,T[i]<=breaks[h+1])
                if h<len(breaks)-2:
                    model.addGenConstrIndicator(period[i,h],True,T[i]+slack<=breaks[h+1])
        for i,j in A:
            model.addConstr(flow[i,j]<=len(N)*x[v,i,j])
            model.addConstr(fuel[i,j]<=(bhi-blo)*x[v,i,j])
            duration=E[i]/ptime[i] if ptime[i]>0 else 0
            model.addGenConstrIndicator(x[v,i,j],True,B[j]==B[i]-fuel[i,j]+E[i])
            model.addGenConstrIndicator(x[v,i,j],True,Q[j]==Q[i]+demand[i])
            for h in H:
                active=model.addVar(vtype=GRB.BINARY,name=f"arc_period[{v},{i},{j},{h}]")
                model.addConstr(active<=x[v,i,j]);model.addConstr(active<=period[i,h]);model.addConstr(active>=x[v,i,j]+period[i,h]-1)
                tt,ee,dd=vals[h,i,j]
                travel.append((service[i]+tt)*active);predicted.append(ee*active)
                model.addGenConstrIndicator(active,True,T[j]==T[i]+service[i]+tt+duration+setup*C[i])
                model.addGenConstrIndicator(active,True,dist[j]==dist[i]+dd)
                model.addGenConstrIndicator(active,True,fuel[i,j]>=ee)
        Av=gp.quicksum(travel);Lv=gp.quicksum(predicted)
        for i in N[:-1]:
            if not ptime[i]:continue
            others=gp.quicksum(setup*C[j]+E[j]/ptime[j] for j in N[:-1] if j!=i and ptime[j]>0)
            model.addGenConstrIndicator(C[i],True,E[i]<=ptime[i]*(latest-dep-Av-others))
            expr=model.addVar(lb=-GRB.INFINITY,name=f"need_expr[{v},{i}]")
            need=model.addVar(lb=0,name=f"need[{v},{i}]")
            model.addConstr(expr==max(blo,target)-ini+Lv-gp.quicksum(E[j] for j in N[:-1] if j!=i))
            # Explicit branch binary makes the closure/slack proof applicable.
            # E[j] <= Bmax-Bmin.  Lv is at most one outgoing arc per node.
            lower_need=max(blo,target)-ini-(len(N)-2)*(bhi-blo)
            upper_need=max(blo,target)-ini+sum(max([0]+[vals[h,k,j][1] for h in H for k,j in A if k==n]) for n in N[:-1])
            sign=model.addVar(vtype=GRB.BINARY,name=f"positive_need[{v},{i}]")
            model.addConstr(need>=expr)
            model.addConstr(need<=expr+max(0,-lower_need)*(1-sign))
            model.addConstr(need<=max(0,upper_need)*sign)
            model.addGenConstrIndicator(C[i],True,E[i]<=need)
        model.addConstr(T[o]==dep);model.addConstr(B[o]==ini);model.addConstr(Q[o]==0);model.addConstr(dist[o]==0)
        model.addConstr(target-B[e]<=min(pc,power[e])*(charge_deadline-T[e]))
        energies.append(B[o]-B[e]+E.sum())
        states[v]=(T,B,Q,dist,E,C);intervals[v]=period
    for i in V:model.addConstr(gp.quicksum(x[v,i,j] for v in W for ii,j in A if ii==i)==1)
    model.setObjective(gp.quicksum(energies),GRB.MINIMIZE)
    model.update()
    validation_model=model.copy() # immutable original rows, before algorithmic no-good cuts
    certificate=optimize_open_model(model,slack,data)
    primal=certificate.pop("primal",None)
    result={**certificate,
      "copy_scope":data.get("copy_scope","Finite supplied visit-copy instance; sufficiency for unlimited revisits is not certified")}
    if primal:
        def value(var):return primal[var.VarName]
        mismatches=[];routes={}
        for v in W:
            T,B,Q,dist,E,C=states[v];period=intervals[v];rows=[]
            for i,j in A:
                if value(x[v,i,j])<0.5:continue
                selected=max(H,key=lambda h:value(period[i,h]))
                # Half-open input convention, with the last interval closed.
                actual=next((h for h in H if breaks[h]-1e-9<=value(T[i])<breaks[h+1]),len(breaks)-2)
                if vals[selected,i,j]!=vals[actual,i,j]:mismatches.append({"vehicle":v,"arc":[i,j],"time":value(T[i]),"selected_period":selected,"actual_period":actual})
                rows.append({"from":i,"to":j,"arrival_time":value(T[i]),"energy_on_arrival":value(B[i]),"charge":value(E[i]),"period":selected})
            routes[v]=rows
        obj=sum(value(B[o])-value(B[e])+sum(value(E[i]) for i in N[:-1]) for T,B,Q,dist,E,C in states.values())
        result["routes"]=routes
        result["feasible_witness_objective"]=obj
        result["verification"]={"independent_objective":obj,"time_period_mismatches":mismatches,"passed":not mismatches and (result["objective_value"] is None or abs(obj-result["objective_value"])<1e-4)}
        if mismatches:
            result["objective_value"]=None;result["status"]="NumericallyUnresolved"
    result['decision_values']=primal or {}
    result['validation']=_validation.audit_gurobi_model(validation_model,values=primal) if primal else None
    if primal:
        result['validation']['open_endpoint_physical_check']=result['verification']
        result['validation']['passed']=result['validation']['passed'] and result['verification']['passed']
        if not result['validation']['passed']:result['status']='validation_failed'
    validation_model.dispose()
    return result

if __name__=="__main__":cli(solve)
