from __future__ import annotations
__doc__ = """Complete source patient dynamics with the selected partitioned relaxation."""
import argparse,json,math,os
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
XS=("U","W","E","M","D")
WORKERS=("phys","nurse","couns","lab")
LOCS=("P","L","S")
def solve(d,time_limit=3600):
    if d.get('appointment_roster_encoding')=='enrolled_primary_care_panels_v1':
        import time,sys,clinic_partition,outpatient_appointments
        started=time.monotonic()
        deadline=min(started+min(3600,time_limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        coarse=dict(d,M_part=d['clinic_partition_assembly']['coarse_parts']);coarse.pop('appointment_roster_encoding')
        first=solve(coarse,max(.01,min(120.,(deadline-time.monotonic())*.12)))
        start={}
        if 'variables' in first:
            decisions=first['variables']
            start=dict(variable_names=list(decisions),values=list(decisions.values()),bound=first['bound'])
        original=clinic_partition.solve_clinic(d,start,sys.modules[__name__],max(0.,deadline-time.monotonic()))
        result=outpatient_appointments.allocate(d,original,sys.modules[__name__],clinic_partition,max(0.,deadline-time.monotonic()))
        result['solver_metadata']['solve_wall_seconds']=time.monotonic()-started
        return result

    H=12*int(d["T"]);parts=int(d["M_part"]);health=range(14);risks=range(2);months=range(H)
    gamma=d["alpha"]*d["beta"]
    if not 0<gamma<=1 or d["q"][13]!=0 or parts<1:raise ValueError("Invalid screening or death-state utility")
    for field in ("theta_untreat","theta_treat"):
        for r in risks:
            for j,row in enumerate(d[field][r]):
                if len(row)!=14 or any(x<0 for x in row) or abs(sum(row)-1)>1e-10:raise ValueError("Transitions must be stochastic")
                if j==13 and (row[13]!=1 or any(row[:13])):raise ValueError("Death must be absorbing")
    P=[]
    for r in risks:
        arr=[sum(d["initial"][X][i][r] for X in XS for i in health)]
        for t in months:arr.append(arr[-1]+sum(d["N"][i][r][t] for i in health))
        P.append(arr)
    K=float(d["K"])
    if K<2*gamma*max(max(v) for v in P)+1-1e-8:raise ValueError("Insufficient McCormick deactivation K")
    m=gp.Model("complete_patient_flow_partitioned_relaxation");m.Params.TimeLimit=time_limit;m.Params.Threads=2;m.Params.MIPGap=1e-4
    m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.NumericFocus=2
    state={X:m.addVars(health,risks,range(H+1),lb=0,ub={(i,r,t):P[r][t] for i in health for r in risks for t in range(H+1)},name=X) for X in XS}
    control={X:m.addVars(health,risks,months,lb=0,name=X) for X in ("R","care","ID","IM","V")}
    U,W,E,M,D=(state[X] for X in XS);R,C,ID,IM,V=(control[X] for X in ("R","care","ID","IM","V"))
    S=m.addVars(risks,months,lb=0,ub=1,name="screen")
    n=m.addVars(WORKERS,LOCS,lb=1,vtype=GRB.INTEGER,name="staff")
    xi=m.addVars(health,risks,months,range(parts),vtype=GRB.BINARY,name="partition")
    m.setObjective(gp.quicksum(d["q"][i]*state[X][i,r,t] for X in XS for i in health for r in risks for t in months),GRB.MAXIMIZE)
    for X in XS:
        for i in health:
            for r in risks:m.addConstr(state[X][i,r,0]==d["initial"][X][i][r],name=f"initial_{X}_{i}_{r}")
    for r in risks:
        tu,td=d["theta_untreat"][r],d["theta_treat"][r]
        for t in months:
            for i in health:
                key=f"{i}_{r}_{t}"
                m.addConstr(U[i,r,t+1]==gp.quicksum(tu[j][i]*(U[j,r,t]-V[j,r,t]) for j in range(7))+d["N"][i][r][t]+tu[0][i]*R[0,r,t],name="untested_"+key)
                m.addConstr(W[i,r,t+1]==gp.quicksum(tu[j][i]*(W[j,r,t]-R[j,r,t]) for j in health)+gp.quicksum(tu[j][i]*V[j,r,t] for j in range(7))+gp.quicksum(tu[j][i]*U[j,r,t] for j in range(7,14)),name="waiting_results_"+key)
                m.addConstr(E[i,r,t+1]==gp.quicksum(tu[j][i]*(R[j,r,t]+E[j,r,t]-IM[j,r,t])-td[j][i]*ID[j,r,t] for j in range(1,14)),name="waiting_care_"+key)
                m.addConstr(ID[i,r,t]==d["z"][i]*C[i,r,t],name="init_treatment_"+key)
                m.addConstr(IM[i,r,t]==(1-d["z"][i])*C[i,r,t],name="init_monitor_"+key)
                m.addConstr(M[i,r,t+1]==gp.quicksum(tu[j][i]*(M[j,r,t]+IM[j,r,t])-td[j][i]*d["z"][j]*M[j,r,t] for j in range(1,14)),name="monitored_"+key)
                m.addConstr(D[i,r,t+1]==gp.quicksum(td[j][i]*(D[j,r,t]+d["z"][j]*M[j,r,t]+ID[j,r,t]) for j in range(1,14)),name="treated_"+key)
                if i<7:m.addConstr(R[i,r,t]<=W[i,r,t]+V[i,r,t],name="sample_available_"+key)
                elif i<13:m.addConstr(R[i,r,t]<=W[i,r,t]+U[i,r,t],name="sample_available_"+key)
                else:m.addConstr(R[i,r,t]==0,name="no_death_test_"+key)
                if 0<i<13:m.addConstr(C[i,r,t]<=E[i,r,t]+R[i,r,t],name="patient_available_"+key)
                else:m.addConstr(C[i,r,t]==0,name="no_ineligible_care_"+key)
                m.addConstr(gp.quicksum(xi[i,r,t,k] for k in range(parts))==1,name="partition_one_"+key)
                for k in range(parts):
                    lo=k*P[r][t]/parts;hi=(k+1)*P[r][t]/parts;zz=xi[i,r,t,k];u=U[i,r,t];v=V[i,r,t];s=S[r,t]
                    name=key+"_"+str(k)
                    m.addConstr(u>=lo*zz,name="part_lower_"+name)
                    m.addConstr(u<=P[r][t]+(hi-P[r][t])*zz,name="part_upper_"+name)
                    m.addConstr(v>=gamma*lo*s-K*(1-zz),name="mc_lower1_"+name)
                    m.addConstr(v<=gamma*hi*s+K*(1-zz),name="mc_upper1_"+name)
                    m.addConstr(v>=gamma*hi*s+gamma*u-gamma*hi-K*(1-zz),name="mc_lower2_"+name)
                    m.addConstr(v<=gamma*lo*s+gamma*u-gamma*lo+K*(1-zz),name="mc_upper2_"+name)
    for year in range(d["T"]):
        tt=range(12*year,12*(year+1))
        expense=gp.quicksum(d["C_S"][i]*V[i,r,t] for i in range(7) for r in risks for t in tt)
        expense+=gp.quicksum(d["C_S"][i]*U[i,r,t] for i in range(7,13) for r in risks for t in tt)
        expense+=gp.quicksum(d["C_X"][i][k]*state[X][i,r,t] for k,X in enumerate(XS) for i in range(13) for r in risks for t in tt)
        expense+=12*gp.quicksum(d["w"][k]*n[worker,loc] for k,worker in enumerate(WORKERS) for loc in LOCS)
        m.addConstr(expense<=d["B"][year],name="annual_budget_"+str(year))
    for t in months:
        load={"P":gp.quicksum(V[i,r,t] for i in range(7) for r in risks)+gp.quicksum(U[i,r,t] for i in range(7,13) for r in risks),
              "L":gp.quicksum(R[i,r,t] for i in range(13) for r in risks),
              "S":gp.quicksum(d["eta_M"][i]*M[i,r,t]+d["eta_D"][i]*D[i,r,t] for i in range(13) for r in risks)}
        for loc in LOCS:
            c=math.log1p(-d["service_alpha"][loc])/d["service_tau"][loc]
            for worker in d["workers_at"][loc]:
                cap=d["A"][loc][worker]/d["y"][loc][worker]
                m.addConstr(load[loc]<=cap*n[worker,loc]+c,name=f"capacity_{loc}_{worker}_{t}")
    # A verified no-voluntary-screening population trajectory is a MIP start,
    # not a substitute for optimization or a reported solution.
    baseline={X:[list(row) for row in d["initial"][X]] for X in XS}
    start_path=os.environ.get("REPAIR_MIPSTART_PATH")
    start_data=json.loads(Path(start_path).read_text(encoding="utf-8-sig")) if start_path else {}
    staff_start=start_data.get("baseline_staff",{})
    for worker in WORKERS:
        for loc in LOCS:
            key=worker+"_"+loc
            if key in staff_start:n[worker,loc].Start=float(staff_start[key])
    for t in range(H+1):
        for r in risks:
            for i in health:
                for X in XS:state[X][i,r,t].Start=baseline[X][i][r]
                if t<H:
                    for X in control:control[X][i,r,t].Start=0
                    part=min(parts-1,max(0,int(baseline["U"][i][r]/P[r][t]*parts)))
                    for k in range(parts):xi[i,r,t,k].Start=int(k==part)
            if t<H:S[r,t].Start=0
        if t==H:break
        nxt={X:[[0.0,0.0] for _ in health] for X in XS}
        for r in risks:
            tu,td=d["theta_untreat"][r],d["theta_treat"][r]
            for i in health:
                nxt["U"][i][r]=sum(tu[j][i]*baseline["U"][j][r] for j in range(7))+d["N"][i][r][t]
                nxt["W"][i][r]=sum(tu[j][i]*baseline["W"][j][r] for j in health)+sum(tu[j][i]*baseline["U"][j][r] for j in range(7,14))
                nxt["E"][i][r]=sum(tu[j][i]*baseline["E"][j][r] for j in range(1,14))
                nxt["M"][i][r]=sum((tu[j][i]-td[j][i]*d["z"][j])*baseline["M"][j][r] for j in range(1,14))
                nxt["D"][i][r]=sum(td[j][i]*(baseline["D"][j][r]+d["z"][j]*baseline["M"][j][r]) for j in range(1,14))
        baseline=nxt
    m.optimize()
    result={"status":int(m.Status),"objective_value":m.ObjVal if m.SolCount else None,"time_limit_seconds":3600,
            "formulation":"Complete patient dynamics with partitioned McCormick relaxation",
            "scope":"The reported objective belongs to the relaxation; equality V=alpha*beta*S*U is not imposed."}
    if m.SolCount:
        mass=max(abs(sum(state[X][i,r,t].X for X in XS for i in health)-P[r][t]) for r in risks for t in range(H+1))
        result.update(variables={v.VarName:v.X for v in m.getVars()},bound=float(m.ObjBound),mip_gap=m.MIPGap,
            independent_patient_conservation={"max_error":mass,"passed":mass<=1e-5})
    return result
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",required=True);p.add_argument("--output",required=True);a=p.parse_args()
    result=solve(json.loads(Path(a.instance).read_text(encoding="utf-8-sig")))
    Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
