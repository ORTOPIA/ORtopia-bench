from __future__ import annotations
import math
import numpy as np

def patient_backbone(d,core):
    gp,GRB,XS,WORKERS,LOCS=core.gp,core.GRB,core.XS,core.WORKERS,core.LOCS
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
    m=gp.Model("complete_patient_flow_partitioned_relaxation");m.Params.TimeLimit=3600;m.Params.Threads=2;m.Params.MIPGap=1e-4
    m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.NumericFocus=2
    state={X:m.addVars(health,risks,range(H+1),lb=0,ub={(i,r,t):P[r][t] for i in health for r in risks for t in range(H+1)},name=X) for X in XS}
    control={X:m.addVars(health,risks,months,lb=0,name=X) for X in ("R","care","ID","IM","V")}
    U,W,E,M,D=(state[X] for X in XS);R,C,ID,IM,V=(control[X] for X in ("R","care","ID","IM","V"))
    S=m.addVars(risks,months,lb=0,ub=1,name="screen")
    n=m.addVars(WORKERS,LOCS,lb=1,vtype=GRB.INTEGER,name="staff")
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
    m.update()
    return m,state,control,S,n,np.asarray(P)

"""Full patient-flow planning MILP with an exact compact encoding of the selected McCormick cell."""
import math
import time
import numpy as np
from scipy import sparse


def original_audit(d,core,base,fields,x,xi,P):
    state,control,S,staff=fields;H=12*d['T'];M=d['M_part'];gamma=d['alpha']*d['beta']
    groups=list(control['V']);g=len(groups);U=np.array([x[state['U'][k].index] for k in groups]);V=np.array([x[control['V'][k].index] for k in groups])
    screen=np.array([x[S[k[1:]].index] for k in groups]);pop=np.array([P[r,t] for i,r,t in groups]);steps=pop/M
    if not np.isfinite(x).all() or xi.shape!=(g,M) or not np.isfinite(xi).all():raise ValueError('Nonfinite values or incorrect patient flow/partition dimensions')
    typ=np.array(base.getAttr('VType'));mask=typ!='C';res=base.getA()@x-np.array(base.getAttr('RHS'));sense=np.array(base.getAttr('Sense'))
    worst=max(np.max(np.array(base.getAttr('LB'))-x,initial=0),np.max(x-np.array(base.getAttr('UB')),initial=0),np.max(abs(x[mask]-np.rint(x[mask])),initial=0),
              np.max(res[sense=='<'],initial=0),np.max(-res[sense=='>'],initial=0),np.max(abs(res[sense=='=']),initial=0),np.max(abs(xi.sum(axis=1)-1)),np.max(abs(xi-np.rint(xi))),-np.min(xi),np.max(xi)-1)
    for i in range(0,g,40):
        z=xi[i:i+40];u=U[i:i+40,None];v=V[i:i+40,None];s=screen[i:i+40,None];p=pop[i:i+40,None];w=steps[i:i+40,None]
        lo=w*np.arange(M);hi=lo+w;inactive=d['K']*(1-z)
        for violation in (lo*z-u,u-p-(hi-p)*z,gamma*lo*s-inactive-v,v-gamma*hi*s-inactive,
                       gamma*hi*s+gamma*u-gamma*hi-inactive-v,v-gamma*lo*s-gamma*u+gamma*lo-inactive):
            worst=max(worst,np.max(violation,initial=0))
    return dict(passed=bool(worst<=1e-5),maximum_source_row_violation=float(worst),objective_recomputed=float(np.asarray(base.getAttr('Obj'))@x+base.ObjCon),
                full_partition_rows=g*(6*M+1),original_constraint_count=base.NumConstrs+g*(6*M+1))


def solve_clinic(d,coarse,core,limit):
    import os
    import gurobipy as gp
    start=time.monotonic()
    deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    coarse_vals=dict(zip(coarse.get('variable_names',()),coarse.get('values',())));M=d['M_part'];gamma=d['alpha']*d['beta']
    base,state,control,S,staff,P=patient_backbone(d,core);base.Params.OutputFlag=0
    base_vars=base.getVars();fields=(state,control,S,staff);groups=list(control['V']);G=len(groups)
    best=-np.inf;candidate=None
    bound=float(coarse.get('bound',max(d['q'])*sum(sum(pop[:-1]) for pop in P)))
    coarse_upper_bound=bound
    # Screening probabilities are fixed only in the incumbent search. The LP/MIP
    # still allocates all care, staffing and service flows under the original budget.
    for factor in ((1.,.8,.35,0.) if coarse_vals else (0.,)):
        fixed=base.copy();vv=fixed.getVars()
        samples={k:coarse_vals.get(v.VarName,0.)*factor for k,v in S.items()}
        for k,value in samples.items():
            s=vv[S[k].index];s.LB=value;s.UB=value
        for k in groups:fixed.addConstr(vv[control['V'][k].index]==gamma*samples[k[1:]]*vv[state['U'][k].index])
        fixed.Params.TimeLimit=max(.01,min(20.,deadline-time.monotonic()));fixed.optimize()
        if fixed.SolCount and fixed.ObjVal>best:best=fixed.ObjVal;candidate=np.array(fixed.getAttr('X'))
        fixed.dispose()
        if candidate is not None and best>=bound-abs(bound)*1.e-4:break
    if candidate is None:raise ValueError('Could not find a fine-feasible care policy for the calibrated annual budgets')
    mn=base.copy();mn.Params.OutputFlag=0;gvars=mn.getVars();code=np.arange(M);bits=int(math.ceil(math.log2(M)));weights=2.**np.arange(bits)
    xi=mn.addMVar((G,M),vtype=gp.GRB.BINARY,name='partition')
    digit=mn.addMVar((G,bits),vtype=gp.GRB.BINARY,name='partition_bit')
    prod=mn.addMVar((G,bits),lb=0,ub=1,name='screen_bit_product')
    mn.addConstr(xi.sum(axis=1)==1);mn.addConstr(xi@code==digit@weights)
    u=gp.MVar.fromlist([gvars[state['U'][k].index] for k in groups]);v=gp.MVar.fromlist([gvars[control['V'][k].index] for k in groups])
    ss=gp.MVar.fromlist([gvars[S[k[1:]].index] for k in groups]);pop=np.array([P[r,t] for i,r,t in groups]);width=pop/M
    for b in range(bits):
        mn.addConstr(prod[:,b]<=digit[:,b]);mn.addConstr(prod[:,b]<=ss);mn.addConstr(prod[:,b]>=ss-(1-digit[:,b]))
    left=width*(digit@weights);screen_left=width*(prod@weights);residual=u-left
    mn.addConstr(residual>=0);mn.addConstr(residual<=width)
    mn.addConstr(v>=gamma*screen_left);mn.addConstr(v<=gamma*(screen_left+width*ss))
    mn.addConstr(v>=gamma*(screen_left+width*ss+residual-width));mn.addConstr(v<=gamma*(screen_left+residual))
    chosen=np.minimum(M-1,np.maximum(0,np.floor(np.array([candidate[state['U'][k].index] for k in groups])/width))).astype(int)
    start_x=np.zeros((G,M),dtype=np.uint8);start_x[np.arange(G),chosen]=1
    check=original_audit(d,core,base,fields,candidate,start_x,P)
    if not check['passed']:raise ValueError(('Source rejected exact-product clinical incumbent',check))
    mn.setAttr('Start',gvars,candidate.tolist());xi.Start=start_x;bit=(chosen[:,None]>>np.arange(bits))&1;digit.Start=bit
    prod.Start=bit*np.array([candidate[S[k[1:]].index] for k in groups])[:,None];mn.update()
    # A fine partition nests in the original coarse partition. The coarse MIP's
    # global upper bound applies to the full refined model after tightening.
    mn.Params.MIPGap=0.;mn.Params.MIPGapAbs=0.;mn.Params.NodefileStart=.5
    optimize_started=time.monotonic()
    mn.Params.TimeLimit=max(0.,deadline-optimize_started)
    mn.optimize()
    optimize_returned=time.monotonic()
    native_status=int(mn.Status);native_seconds=float(mn.Runtime)
    native_objective=float(mn.ObjVal) if mn.SolCount else -np.inf
    x=candidate;actual=start_x;final=check
    if native_objective>=check['objective_recomputed']:
        point=np.array(mn.getAttr('X',gvars));cells=np.rint(xi.X).astype(np.uint8)
        audit=original_audit(d,core,base,fields,point,cells,P)
        if audit['passed'] and abs(audit['objective_recomputed']-native_objective)<=1.e-5:
            x,actual,final=point,cells,audit
    objective=float(final['objective_recomputed'])
    try:nativebound=mn.ObjBound
    except (AttributeError,gp.GurobiError):nativebound=gp.GRB.INFINITY
    if math.isfinite(nativebound) and abs(nativebound)<1.e90 and nativebound>=objective-1.e-5:
        bound=max(objective,min(bound,nativebound))
    proven=native_status==gp.GRB.OPTIMAL and abs(native_objective-objective)<=1.e-5 and math.isclose(bound,objective,rel_tol=1.e-13,abs_tol=1.e-8)
    if proven:bound=objective
    names=base.getAttr('VarName')+[f'partition[{i},{r},{t},{j}]' for i,r,t in groups for j in range(M)]
    result=dict(status='optimal' if proven else 'feasible_not_proven_optimal',objective=objective,objective_value=objective,best_bound=bound,
              certified_relative_gap=max(0,bound-objective)/max(1,abs(objective)),native_status=native_status,native_seconds=native_seconds,validation=final,variable_names=names,values=[*x.tolist(),*actual.ravel().tolist()],
              solver_metadata={'actual_counts':{'variables':int(mn.NumVars),'constraints':int(mn.NumConstrs)},'original_variables':len(names),'original_constraints':final['original_constraint_count'],'coarse_upper_bound':coarse_upper_bound,
                               'full_model_optimality_proven':proven,'native_time_limit_seconds':float(mn.Params.TimeLimit),
                               'native_started_monotonic':optimize_started,'native_returned_monotonic':optimize_returned,
                               'native_termination_reason':{gp.GRB.OPTIMAL:'global_optimality_proof',gp.GRB.TIME_LIMIT:'instance_time_limit',gp.GRB.MEM_LIMIT:'native_memory_limit'}.get(native_status,'native_stop'),
                               'solve_wall_seconds':time.monotonic()-start})
    mn.dispose();base.dispose();return result


def check_submission(d,candidate,core,ctx=None):
    try:
        base,state,control,S,n,P=patient_backbone(d,core);groups=list(control['V']);M=d['M_part'];names=base.getAttr('VarName')+[f'partition[{i},{r},{t},{j}]' for i,r,t in groups for j in range(M)]
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
        if key in candidate:raw=candidate[key]
        else:
            if len(candidate['variable_names'])!=len(names) or len(candidate['values'])!=len(names):raise ValueError('Incorrect clinical variable count')
            raw=candidate['values'] if candidate['variable_names']==names else dict(zip(candidate['variable_names'],candidate['values'],strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(raw,dict) and any(k not in raw for k in names[:5]))):
            from field_alignment import align_variable_values
            raw=align_variable_values(ctx,names,raw,key)
        if len(raw)!=len(names):raise ValueError('Incorrect original coordinate count')
        point=np.fromiter((raw[k] for k in names),dtype=float,count=len(names)) if isinstance(raw,dict) else np.asarray(raw,dtype=float)
        if point.shape!=(len(names),):raise ValueError('Expected one numeric value per clinical variable')
        report=original_audit(d,core,base,(state,control,S,n),point[:base.NumVars],point[base.NumVars:].reshape(len(groups),M),P)
        for key in ['objective','objective_value']:
            if key in candidate:
                val=float(candidate[key])
                if not math.isfinite(val) or abs(val-report['objective_recomputed'])>1.e-5:raise ValueError('Incorrect health-utility objective')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,point.tolist()))
        base.dispose();return report
    except (ValueError,KeyError,TypeError,OverflowError,IndexError) as ex:
        return dict(passed=False,violation=str(ex))
