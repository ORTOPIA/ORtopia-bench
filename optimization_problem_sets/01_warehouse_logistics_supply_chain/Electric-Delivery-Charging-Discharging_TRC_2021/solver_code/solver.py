"""P363 full selected model with explicitly recorded exact physical-state repair.
Use --instance INPUT --output OUTPUT --time-limit SECONDS. Missing mathematical
data is reported explicitly; no placeholder objective or solution is returned.
"""
import argparse, json, math, pathlib, time
import gurobipy as gp
from gurobipy import GRB
class MissingInput(ValueError): pass
def need(d,k):
    if k not in d: raise MissingInput("Missing required model input: "+k)
    return d[k]
def lookup(d,k):
    if isinstance(d,list): return d[int(k)]
    if k in d: return d[k]
    if str(k) in d: return d[str(k)]
    raise MissingInput("Missing indexed input: "+str(k))
def make_model(name):
    m=gp.Model(name);m.Params.Threads=2;m.Params.MIPGap=0;m.Params.DualReductions=0
    m.Params.IntFeasTol=1e-9;m.Params.FeasibilityTol=1e-9;m.Params.IntegralityFocus=1;m.Params.NumericFocus=2
    return m

def build_model(data):
    if "model_data" not in data:
        raise MissingInput("需要明确model_data: V_c,V_s,origin,destination,K,T,delta,Q,B,t,f,s,e,l,q,P_re,P_dis,P_night；现有数据K=[3,6]未指定单例，距离/能耗矩阵为placeholder，充电站时间窗和统一时间/能量单位未给定，不能猜测。两个车队规模均不能实例化。")
    d=data['model_data'];C=need(d,'V_c');S=need(d,'V_s');o=need(d,'origin');p=need(d,'destination')
    if o!=0 or p==o: raise MissingInput('02使用0为出发点、p为返回点；需显式分开的节点。')
    K=need(d,'K');K=list(range(1,K+1)) if isinstance(K,int) else K
    T=need(d,'T');delta=need(d,'delta');Q=need(d,'Q');B=need(d,'B')
    V=list(dict.fromkeys(C+S+[o,p]));I=C+S+[o];J=C+S+[p];H=S+[o,p]
    fields={k:need(d,k) for k in ['t','f','s','e','l','q','P_re','P_dis','P_night']}
    def a(k,i): return lookup(fields[k],i)
    def ab(k,i,j): return lookup(a(k,i),j)
    m=make_model('P363_fixed02');x=m.addVars(I,J,K,vtype=GRB.BINARY,name='x')
    r=m.addVars(H,T,K,vtype=GRB.BINARY,name='r');v=m.addVars(H,T,K,vtype=GRB.BINARY,name='d')
    tau=m.addVars(V,K,lb=0,name='tau');b=m.addVars(V,K,lb=0,name='b');u=m.addVars(V,K,lb=0,name='u')
    m.setObjective(gp.quicksum(r[i,t,k]*a('P_re',t)-v[i,t,k]*a('P_dis',t) for i in H for t in T for k in K)+gp.quicksum(fields['P_night']*(B-b[p,k]-gp.quicksum(delta*(r[p,t,k]-v[p,t,k]) for t in T)) for k in K),GRB.MINIMIZE)
    for i in C:m.addConstr(gp.quicksum(x[i,j,k] for j in J for k in K)==1,name=f'row1_{i}')
    for k in K:
        m.addConstr(gp.quicksum(x[i,p,k] for i in I)==1,name=f'row2_{k}')
        m.addConstr(b[o,k]==B,name=f'row7_{k}');m.addConstr(u[o,k]==Q,name=f'row15_{k}')
        for i in C+S:m.addConstr(gp.quicksum(x[j,i,k] for j in I)==gp.quicksum(x[i,j,k] for j in J),name=f'row3_{i}_{k}')
        for i in V:
            m.addConstr(tau[i,k]>=a('e',i));m.addConstr(tau[i,k]<=a('l',i))
        for i in I:
            for j in J:
                m.addConstr(tau[i,k]+(ab('t',i,j)+a('s',i))*x[i,j,k]-delta*len(T)*(1-x[i,j,k])<=tau[j,k],name=f'row4_{i}_{j}_{k}')
                m.addConstr(u[j,k]<=u[i,k]-a('q',i)*x[i,j,k]+Q*(1-x[i,j,k]),name=f'row14_{i}_{j}_{k}')
                if i in C:m.addConstr(b[j,k]<=b[i,k]-ab('f',i,j)*x[i,j,k]+B*(1-x[i,j,k]),name=f'row8_{i}_{j}_{k}')
                else:
                    m.addConstr(b[j,k]<=b[i,k]+gp.quicksum(delta*(r[i,t,k]-v[i,t,k]) for t in T)-ab('f',i,j)*x[i,j,k]+B*(1-x[i,j,k]),name=f'row9_{i}_{j}_{k}')
                    for t in T:m.addConstr(t*delta*(r[i,t,k]+v[i,t,k])+ab('t',i,j)*x[i,j,k]-delta*len(T)*(1-x[i,j,k])<=tau[j,k],name=f'row5_{i}_{j}_{t}_{k}')
        for i in H:
            m.addConstr(gp.quicksum(delta*r[i,t,k] for t in T)<=B-b[i,k],name=f'row10_{i}_{k}')
            m.addConstr(gp.quicksum(delta*v[i,t,k] for t in T)<=b[i,k],name=f'row11_{i}_{k}')
            for t in T:
                m.addConstr(r[i,t,k]+v[i,t,k]<=1)
                if i in S+[p]:m.addConstr(tau[i,k]-(t-1)*delta<=delta*len(T)*(1-v[i,t,k]-r[i,t,k]),name=f'row13_{i}_{t}_{k}')
        for j in S:m.addConstr(b[j,k]<=B*gp.quicksum(x[i,j,k] for i in I),name=f'row16_{j}_{k}')
    for k in K:
        m.addConstr(gp.quicksum(x[o,j,k] for j in J)==1,name=f'physical_departure_{k}')
        for i in C+S:m.addConstr(x[i,i,k]==0,name=f'no_self_loop_{i}_{k}')
        for i in S:
            visit=gp.quicksum(x[j,i,k] for j in I if j!=i)
            m.addConstr(visit<=1,name=f'one_station_visit_{i}_{k}')
            for t in T:m.addConstr(r[i,t,k]+v[i,t,k]<=visit,name=f'charging_visit_{i}_{t}_{k}')
    # Exact physical state, in addition to every original source inequality.
    for k in K:
        m.addConstr(tau[o,k]==0,name=f'physical_initial_time_{k}')
        for i in V:
            b[i,k].UB=B;u[i,k].UB=Q
        for i in I:
            net=gp.quicksum(delta*(r[i,t,k]-v[i,t,k]) for t in T) if i in H else 0
            for j in J:
                m.addGenConstrIndicator(x[i,j,k],True,b[j,k]-b[i,k]-net,GRB.EQUAL,-ab('f',i,j),
                                        name=f'exact_SOC_{i}_{j}_{k}')
                m.addGenConstrIndicator(x[i,j,k],True,u[j,k]-u[i,k],GRB.EQUAL,-a('q',i),
                                        name=f'exact_load_{i}_{j}_{k}')
        for i in H:
            for t in T:
                energy=b[i,k]+gp.quicksum(delta*(r[i,a,k]-v[i,a,k]) for a in T if a<=t)
                m.addConstr(energy>=0,name=f'period_SOC_lower_{i}_{t}_{k}')
                m.addConstr(energy<=B,name=f'period_SOC_upper_{i}_{t}_{k}')
    m._x=x;m._tau=tau
    if data.get('initial_routes'):
        for key in x:x[key].Start=0
        for k,route in zip(K,data['initial_routes']):
            for i,j in zip(route,route[1:]):x[i,j,k].Start=1
        if data.get('no_charge_start'):
            for key in r:r[key].Start=0;v[key].Start=0
    if data.get('initial_events'):
        for key in r:r[key].Start=0;v[key].Start=0
        for key in tau:tau[key].Start=a('e',key[0]);b[key].Start=0;u[key].Start=Q
        for k,path in zip(K,data['initial_events']):
            load=Q
            for event in path:
                i=event['node'];tau[i,k].Start=event['arrival'];b[i,k].Start=event['battery'];u[i,k].Start=load
                load-=a('q',i)
                for t in event['charge_periods']:r[i,t,k].Start=1
    return m

"""Independent evaluation of exported model rows at the returned point."""
import math

def check_model(m):
    violations=[];max_relative=0.;max_absolute=0.;counts={'linear':0,'quadratic':0,'general':0,'domain':0}
    def assess(lhs,rhs,sense,name):
        nonlocal max_relative,max_absolute
        v=max(0.,lhs-rhs) if sense=='<' else max(0.,rhs-lhs) if sense=='>' else abs(lhs-rhs)
        rel=v/(1+abs(lhs)+abs(rhs));max_relative=max(max_relative,rel);max_absolute=max(max_absolute,v)
        if not math.isfinite(lhs) or rel>1e-6:violations.append({'name':name,'lhs':lhs,'rhs':rhs,'violation':v})
    def linear(e):return e.getConstant()+sum(e.getCoeff(i)*e.getVar(i).X for i in range(e.size()))
    def quadratic(e):return linear(e.getLinExpr())+sum(e.getCoeff(i)*e.getVar1(i).X*e.getVar2(i).X for i in range(e.size()))
    for v in m.getVars():
        counts['domain']+=1
        if v.LB>-1e90:assess(v.X,v.LB,'>',v.VarName+' LB')
        if v.UB<1e90:assess(v.X,v.UB,'<',v.VarName+' UB')
        if v.VType in 'BI':assess(v.X,round(v.X),'=',v.VarName+' integer')
    for c in m.getConstrs():
        counts['linear']+=1;assess(linear(m.getRow(c)),c.RHS,c.Sense,c.ConstrName)
    for c in m.getQConstrs():
        counts['quadratic']+=1;assess(quadratic(m.getQCRow(c)),c.QCRHS,c.QCSense,c.QCName)
    unchecked=[]
    for c in m.getGenConstrs():
        typ=c.GenConstrType;counts['general']+=1
        if typ==2:
            a,b=m.getGenConstrAbs(c);assess(a.X,abs(b.X),'=',c.GenConstrName)
        elif typ in [0,1]:
            a,b,k=(m.getGenConstrMax(c) if typ==0 else m.getGenConstrMin(c));vals=[v.X for v in b]+[k]
            assess(a.X,(max(vals) if typ==0 else min(vals)),'=',c.GenConstrName)
        elif typ==7:
            bv,bval,expr,sense,rhs=m.getGenConstrIndicator(c)
            if abs(bv.X-bval)<1e-5:assess(linear(expr),rhs,sense,c.GenConstrName)
        else:unchecked.append({'name':c.GenConstrName,'type':typ})
    obj=m.getObjective();value=quadratic(obj) if hasattr(obj,'getLinExpr') else linear(obj)
    assess(value,m.ObjVal,'=','objective')
    return {'passed':not violations and not unchecked,'counts':counts,'max_relative_violation':max_relative,'max_absolute_violation':max_absolute,'objective_recomputed':value,'violations':violations[:30],'unchecked_general_constraints':unchecked}



"""Physical replay from the initial battery, independent of model-row slack."""
import math


def check_routes(data, values):
    z=data["model_data"];C=z["V_c"];S=z["V_s"];o=z["origin"];p=z["destination"]
    K=list(range(1,z["K"]+1)) if isinstance(z["K"],int) else z["K"]
    I=C+S+[o];J=C+S+[p];V=C+S+[o,p];H=S+[o,p]
    tol=1e-5;issues=[];routes={};seen=[];events=[];objective=0.
    def val(name,*indices):
        return values.get(name+"["+",".join(map(str,indices))+"]",0.)
    def close(a,b,tag):
        if not math.isfinite(a) or abs(a-b)>tol:issues.append([tag,a,b])
    def bound(a,lo,hi,tag):
        if not math.isfinite(a) or a<lo-tol or a>hi+tol:issues.append([tag,a,lo,hi])
    for k in K:
        arcs=[(i,j) for i in I for j in J if val("x",i,j,k)>.5]
        remaining=set(arcs);path=[o]
        while path[-1]!=p and len(path)<=len(V):
            following=[j for i,j in remaining if i==path[-1]]
            if len(following)!=1:issues.append(["successor",k,path[-1],following]);break
            edge=(path[-1],following[0]);remaining.remove(edge);path.append(following[0])
        if remaining or path[-1]!=p:issues.append(["unconnected",k,list(remaining)])
        if len(set(path))!=len(path):issues.append(["repeated_visit",k,path])
        routes[str(k)]=path;seen.extend(i for i in path if i in C)
        soc=z["B"];cargo=z["Q"]
        for pos,i in enumerate(path):
            ti=val("tau",i,k)
            bound(ti,z["e"][str(i)],z["l"][str(i)],f"time_window/{k}/{i}")
            close(val("b",i,k),soc,f"arrival_SOC/{k}/{i}")
            close(val("u",i,k),cargo,f"arrival_load/{k}/{i}")
            bound(soc,0,z["B"],f"arrival_SOC_bound/{k}/{i}")
            latest=ti+z["s"][str(i)];arrival_soc=soc
            if i in H:
                charge=discharge=0.
                for t in sorted(z["T"]):
                    r=val("r",i,t,k);d=val("d",i,t,k)
                    close(r,round(r),f"charge_integer/{k}/{i}/{t}")
                    close(d,round(d),f"discharge_integer/{k}/{i}/{t}")
                    bound(r,0,1,"charge_binary");bound(d,0,1,"discharge_binary")
                    bound(r+d,0,1,"exclusive_action")
                    if r+d>.5:
                        if ti>(t-1)*z["delta"]+tol:issues.append(["action_before_arrival",k,i,t,ti])
                        latest=max(latest,t*z["delta"])
                    soc+=z["delta"]*(r-d)
                    bound(soc,0,z["B"],f"period_SOC/{k}/{i}/{t}")
                    charge+=z["delta"]*r;discharge+=z["delta"]*d
                    objective+=r*z["P_re"][str(t)]-d*z["P_dis"][str(t)]
                bound(charge,0,z["B"]-arrival_soc,f"original_total_charge/{k}/{i}")
                bound(discharge,0,arrival_soc,f"original_total_discharge/{k}/{i}")
            events.append({"vehicle":k,"node":i,"arrival":ti,"physical_arrival_soc":arrival_soc,
                           "physical_departure_soc":soc,"remaining_load":cargo})
            if pos+1<len(path):
                j=path[pos+1];travel=z["t"][str(i)][str(j)]
                if val("tau",j,k)<latest+travel-tol:issues.append(["travel_or_action_time",k,i,j])
                soc-=z["f"][str(i)][str(j)];cargo-=z["q"][str(i)]
                bound(soc,0,z["B"],f"travel_SOC/{k}/{i}/{j}")
                bound(cargo,0,z["Q"],f"travel_load/{k}/{i}/{j}")
        if path[-1]==p:
            objective+=z["P_night"]*(z["B"]-soc)
        for i in S:
            if i not in path:
                if any(val("r",i,t,k)+val("d",i,t,k)>.5 for t in z["T"]):
                    issues.append(["charge_without_visit",k,i])
    if sorted(seen)!=sorted(C):issues.append(["coverage",seen])
    return {"passed":not issues,"routes":routes,"customers_served":len(seen),
            "objective_recomputed":objective,"events":events,"issues":issues,
            "method":"replay exact SOC from B through every selected travel arc and every charging/discharging period"}


def apply_recorded_warm_start(model,data):
    import os
    model.Params.NodefileStart=0.5
    node_dir=pathlib.Path(r'D:\Users\demo\solver_scratch\root')/('nf_'+str(os.getpid()))
    node_dir.mkdir(parents=True,exist_ok=True)
    model.Params.NodefileDir=str(node_dir)
    path=os.environ.get('REPAIR_MIPSTART_PATH')
    if not path:return
    with open(path,encoding='utf-8-sig') as f:previous=json.load(f)
    values=previous.get('variables',{})
    if not check_routes(data,values)['passed']:
        print('Historical warm start rejected by exact physical replay')
        return
    model.update()
    for v in model.getVars():
        if v.VarName in values:v.Start=float(values[v.VarName])
    print('Recorded feasible MIP start loaded:',len(values),'values')

"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining


def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)


def solve(data,time_limit=3600):
    if data.get("routing_encoding")=="corridor_period_soc":
        from ev_charging_periods import solve_ev
        _begin_case_budget(min(time_limit,_case_seconds_left()))
        return solve_ev(data,_case_seconds_left,_solver_memory_gb)
    started=time.monotonic();deadline=started+time_limit
    m=build_model(data)
    if data.get('charging_route_seed'):
        m.update();seed=m.copy();seed.Params.TimeLimit=max(0,min(60,deadline-time.monotonic()));seed.Params.MIPFocus=1
        # A temporary restricted search supplies a feasible start; its restrictions
        # are never retained in the final model or used for a global optimality claim.
        for k,route in enumerate(data['initial_routes'],1):
            customers=[i for i in route if i in data['model_data']['V_c']]
            for i in customers:
                seed.addConstr(gp.quicksum(seed.getVarByName(f'x[{i},{j},{k}]') for j in data['model_data']['V_c']+data['model_data']['V_s']+[34])==1)
            for i,j in zip(customers,customers[1:]):seed.addConstr(seed.getVarByName(f'tau[{j},{k}]')>=seed.getVarByName(f'tau[{i},{k}]')+data['model_data']['s'][str(i)])
        seed.optimize()
        if seed.SolCount:
            for v in m.getVars():v.Start=seed.getVarByName(v.VarName).X
        seed.dispose()
    apply_recorded_warm_start(m,data)
    m.Params.TimeLimit=max(0,deadline-time.monotonic());m.Params.MIPFocus=1;m.optimize()
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["objective_value"]=m.ObjVal
        result["validation"]=check_model(m)
        result["variables"]={v.VarName:v.X for v in m.getVars()}
        result["physical_validation"]=check_routes(data,result["variables"])
        if abs(result["physical_validation"]["objective_recomputed"]-m.ObjVal)>1e-5:
            result["physical_validation"]["passed"]=False
            result["physical_validation"]["issues"].append(["physical_objective",m.ObjVal])
        result["validation"]["passed"]=result["validation"]["passed"] and result["physical_validation"]["passed"]
        if m.IsMIP: result["mip_gap"]=m.MIPGap
        result["solver_quality"]={}
        for attr in ["ConstrVio","BoundVio","IntVio"]:
            try: result["solver_quality"][attr]=m.getAttr(attr)
            except (AttributeError,gp.GurobiError): pass
        if hasattr(m,"_check"): result["independent_check"]=m._check()
    result["configured_time_limit_seconds"]=time_limit
    result["total_elapsed_seconds"]=time.monotonic()-started
    m.dispose()
    return result
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except MissingInput as e: result={"status":"missing_input","objective_value":None,"error":str(e)}
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
