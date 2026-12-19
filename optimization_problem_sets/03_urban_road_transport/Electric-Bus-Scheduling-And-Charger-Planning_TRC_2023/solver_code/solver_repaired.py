"""Implementation reconciled to the selected immutable 02_mathematical_model.tex.
Use --instance INPUT --output OUTPUT --time-limit SECONDS. Missing mathematical
data is reported explicitly; no placeholder objective or solution is returned.
"""
import argparse, json, math, pathlib
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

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
    return m

def build_model(data):
    if 'model_data' not in data:raise MissingInput('当前total_trips=237但仅1条trip_nodes，且缺完整T_s/T_f/T_i/Tprime_i/Tf_i/K_i、能耗与空驶时间、Omega/l_k/h_kn映射和扩展启用选择。不能重造236条行程或用五条简化约束代替02。')
    d=data['model_data'];T=need(d,'T');Ts=need(d,'T_s');Tf=need(d,'T_f');K=need(d,'K');C=need(d,'C');Cp=need(d,'C_prime');N=need(d,'N');extension=need(d,'include_extension')
    fields={k:need(d,k) for k in ['T_i','Tprime_i','Tf_i','K_i','start','finish','F','l','Omega','p','h','b','d','sigma','lambda','t_end','t_start','u','a_upp','a_low','D','e_d','e_end','e_start','e_u','D_max','q','q_next','M']}
    def a(k,*ix):
        z=fields[k]
        for i in ix:z=lookup(z,i)
        return z
    m=make_model('P124_repaired_source');arcs=[(i,j,k) for i in T for j in a('Tf_i',i) for k in K]+[(a('start',c),i,k) for c in Cp for i in T for k in K];X=m.addVars(arcs,vtype=GRB.BINARY,name='X');Y=m.addVars(T,C,vtype=GRB.BINARY,name='Y');W=m.addVars(T,N,C,vtype=GRB.BINARY,name='W');G=m.addVars(T,N,C,lb=0,name='G');B=m.addVars(T,lb=0,name='B');tau=m.addVars(T,C,lb=0,name='tau')
    TT=m.addVars([(i,j,k) for i in T for j in a('T_i',i) for k in K],lb=0,name='T');MM=a('M')
    def x(i,j,k):
        if (i,j,k) not in X:raise MissingInput(f'02引用域外X[{i},{j},{k}]，特别是式9的Tprime_i反向索引；不能自动补零或新增变量。')
        return X[i,j,k]
    obj=gp.quicksum(a('l',k)*x(a('start',c),j,k) for j in T for k in K for c in Cp)
    obj+=a('Omega')*gp.quicksum(Y[i,c] for i in T for c in C)+gp.quicksum(a('p',n,c)*G[i,n,c] for i in T for n in N for c in C)
    obj+=gp.quicksum(a('h',k,n)*(gp.quicksum(TT[i,j,k] for j in a('T_i',i))+gp.quicksum(a('d',i)*x(i,j,k) for j in a('Tf_i',i))+gp.quicksum(a('t_start',i,c)*x(a('start',c),i,k)+a('t_end',i,c)*x(i,a('finish',c),k) for c in Cp)) for i in T for k in K for n in N)
    m.setObjective(obj)
    for i in T:
        m.addConstr(gp.quicksum(x(j,i,k) for j in a('Tprime_i',i) for k in a('K_i',i))==1,name=f'row2_{i}')
        m.addConstr(gp.quicksum(x(i,j,k) for j in a('Tf_i',i) for k in a('K_i',i))==1,name=f'row3_{i}')
        m.addConstr(B[i]<=gp.quicksum(a('a_upp')*a('D',k)*x(j,i,k) for j in a('Tprime_i',i) for k in K),name=f'row8_{i}')
        m.addConstr(gp.quicksum(W[i,n,c] for n in N for c in C)<=1,name=f'row15_{i}')
        for k in K:
            m.addConstr(gp.quicksum(x(j,i,k) for j in a('Tprime_i',i))-gp.quicksum(x(i,j,k) for j in a('Tf_i',i))==0,name=f'row4_{i}_{k}')
            m.addConstr(B[i]-a('e_d',i,k)-gp.quicksum(a('e_end',i,c,k)*Y[i,c] for c in C)>=gp.quicksum(a('a_low')*a('D',k)*x(i,j,k) for j in a('Tf_i',i)),name=f'row9_{i}_{k}')
            charge=gp.quicksum(G[i,n,c] for n in N for c in C)
            m.addConstr(B[i]-a('a_upp')*a('D',k)-a('e_d',i,k)+charge-gp.quicksum(a('e_end',i,c,k)*Y[i,c] for c in C)>=MM*(gp.quicksum(x(i,j,k) for j in a('F'))-1),name=f'row10_{i}_{k}')
            for j in a('T_i',i):
                m.addConstr(a('b',i)-a('b',j)+a('d',i)+TT[i,j,k]+charge/a('sigma',k)+a('lambda')*gp.quicksum(Y[i,c] for c in C)<=MM*(1-x(i,j,k)),name=f'row6_{i}_{j}_{k}')
                m.addConstr(TT[i,j,k]-gp.quicksum(tau[i,c]+(a('t_end',i,c)+a('t_start',j,c))*Y[i,c] for c in C)+a('u',i,j)*(gp.quicksum(Y[i,c] for c in C)-1)>=MM*(x(i,j,k)-1),name=f'row7_{i}_{j}_{k}')
                m.addConstr(B[i]-B[j]-a('e_d',i,k)-gp.quicksum((a('e_end',i,c,k)+a('e_start',j,c,k))*Y[i,c] for c in C)-a('e_u',i,j,k)*(1-gp.quicksum(Y[i,c] for c in C))+charge>=MM*(x(i,j,k)-1),name=f'row11_{i}_{j}_{k}')
        for c in C:
            m.addConstr(gp.quicksum(G[i,n,c] for n in N)<=a('D_max')*Y[i,c],name=f'row12_{i}_{c}')
            time=tau[i,c]+(a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda'))*Y[i,c]
            m.addConstr(gp.quicksum(W[i,n,c]*a('q',n) for n in N)<=time,name=f'row13lower_{i}_{c}')
            m.addConstr(time<=gp.quicksum(W[i,n,c]*a('q_next',n) for n in N),name=f'row13upper_{i}_{c}')
        for n in N:m.addConstr(gp.quicksum(G[i,n,c] for c in C)<=a('D_max')*gp.quicksum(W[i,n,c] for c in C),name=f'row14_{i}_{n}')
    for c in Cp:
        for k in K:m.addConstr(gp.quicksum(x(a('start',c),i,k)-x(i,a('finish',c),k) for i in T)==0,name=f'row5_{c}_{k}')
    # Explicit corrected source extension with finite existing connector limits.
    Z=m.addVars(C,vtype=GRB.BINARY,name='Z');A=m.addVars(C,lb=0,vtype=GRB.INTEGER,name='A');V=m.addVars(T,N,C,vtype=GRB.BINARY,name='V')
    m.setObjective(obj+gp.quicksum(d['r1'][c]*Z[c]+d['r2'][c]*A[c] for c in C))
    for i,j,k in X:
        if (i in T and k not in a('K_i',i)) or (j in T and k not in a('K_i',j)):X[i,j,k].UB=0
    for i,j,k in TT:m.addConstr(TT[i,j,k]<=MM*X[i,j,k],name=f'active_deadhead_{i}_{j}_{k}')
    for c in C:
        A[c].UB=d['charger_capacity'][c];m.addConstr(A[c]<=d['charger_capacity'][c]*Z[c],name=f'charger_activation_{c}')
        m.addConstr(gp.quicksum(Y[i,c] for i in T)<=len(T)*Z[c],name=f'row19_{c}')
        for n in N:m.addConstr(gp.quicksum(V[i,n,c] for i in T)<=A[c],name=f'row21_{n}_{c}')
        for i in T:
            tau[i,c].UB=1440;m.addConstr(gp.quicksum(W[i,n,c] for n in N)==Y[i,c],name=f'start_once_{i}_{c}')
            for n in N:
                if a('q_next',n)<a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda'):W[i,n,c].UB=0
                m.addConstr(V[i,n,c]<=gp.quicksum(W[i,n0,c] for n0 in N if n0<=n),name=f'occupancy_after_start_{i}_{n}_{c}')
            for k in K:
                selected=gp.quicksum(x(j,i,k) for j in a('Tprime_i',i))
                total=gp.quicksum(G[i,n,c] for n in N)
                m.addConstr(B[i]<=a('D',k)-a('e_start',i,c,k)+MM*(1-x(a('start',c),i,k)),name=f'initial_energy_{i}_{c}_{k}')
                m.addConstr(Y[i,c]>=x(i,a('finish',c),k),name=f'finish_charge_station_{i}_{c}_{k}')
                m.addConstr(B[i]-a('e_d',i,k)-a('e_end',i,c,k)+total<=a('D',k)+MM*(2-selected-Y[i,c]),name=f'no_overcharge_{i}_{c}_{k}')
                time=tau[i,c]+(a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda'))*Y[i,c]
                m.addConstr(time+total/a('sigma',k)<=1440+MM*(1-selected),name=f'charging_horizon_{i}_{c}_{k}')
                for n in N:
                    if a('q_next',n)<a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda'):continue
                    for nn in N:
                        if nn<n:continue
                        m.addConstr(time+G[i,n,c]/a('sigma',k)<=a('q',nn)+MM*(V[i,nn,c]-W[i,n,c]+2-selected),name=f'row20_units_{i}_{n}_{nn}_{c}_{k}')
    m.update();scope=locals();_warm124(m,scope)
    m._check=lambda:_check124(m,scope)[0]
    m._trip_schedule=lambda:_check124(m,scope)[1]
    return m

def solve(data,time_limit=3600):
    if data.get('tariff_assembly') in ('time_grid_v1','physical_depot_catalogue_v1'):
        import importlib.util,sys
        from pathlib import Path
        from bus_tariff import optimize_grid
        path=Path(__file__).resolve().parents[1]/'generator.py'
        spec=importlib.util.spec_from_file_location('registered_bus_tariff_generator',path)
        generator=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        archive=generator.embedded_data_json(generator._template_files('solutions/I001')[0])
        if data.get('tariff_assembly')=='physical_depot_catalogue_v1':
            import depot_tariffs,bus_neighborhood,bus_tariff
            return depot_tariffs.solve(data,archive,sys.modules[__name__],bus_tariff,bus_neighborhood,time_limit)
        return optimize_grid(data,archive,sys.modules[__name__],time_limit)
    m=build_model(data);m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-7;m.Params.IntFeasTol=1e-8;m.optimize()
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["objective_value"]=m.ObjVal
        result["variables"]={v.VarName:v.X for v in m.getVars()}
        if m.IsMIP: result["mip_gap"]=m.MIPGap
        result["solver_quality"]={}
        for attr in ["ConstrVio","BoundVio","IntVio"]:
            try: result["solver_quality"][attr]=m.getAttr(attr)
            except (AttributeError,gp.GurobiError): pass
        if hasattr(m,"_check"):
            result["validation"]=m._check();result["trip_schedule"]=m._trip_schedule()
        complete_check=_validation.audit_gurobi_model(m)
        result['validation']['coded_model']=complete_check
        result['validation']['passed']=result['validation']['passed'] and complete_check['passed']
        result['decision_values']=result['variables']
        if not result['validation']['passed']:result['status']='validation_failed'
    return result

def _warm124(m,s):
    d=s['d'];T=s['T'];K=s['K'];C=s['C'];a=s['a'];X=s['X'];B=s['B'];TT=s['TT'];Y=s['Y'];G=s['G'];W=s['W'];V=s['V'];tau=s['tau'];A=s['A'];Z=s['Z'];N=s['N']
    for v in m.getVars():v.Start=0
    buses=[];energy={};assign={};typ={};startuses={c:0 for c in C}
    for i in sorted(T,key=lambda q:(a('b',q),q)):
        options=[]
        for b in buses:
            j=b['trips'][-1];k=b['k']
            if k not in a('K_i',i) or i not in a('T_i',j):continue
            arrival=a('b',j)+a('d',j)+a('u',j,i);bj=energy[j]-a('e_d',j,k)-a('e_u',j,i,k)
            if arrival<=a('b',i)-1e-7 and bj-a('e_d',i,k)-a('e_end',i,b['c'],k)>=a('a_low')*a('D',k)+1e-7:options.append((a('b',i)-arrival,b,bj))
        if options:
            _,bus,bi=min(options,key=lambda q:q[0]);j=bus['trips'][-1];k=bus['k'];X[j,i,k].Start=1;TT[j,i,k].Start=a('u',j,i);bus['trips'].append(i)
        else:
            k=a('K_i',i)[0];c=min(C,key=lambda q:startuses[q]/d['charger_capacity'][q]);startuses[c]+=1;bi=a('D',k)-a('e_start',i,c,k);bus={'k':k,'c':c,'trips':[i]};buses.append(bus);X[a('start',c),i,k].Start=1
        energy[i]=bi;B[i].Start=bi;assign[i]=len(buses) if len(bus['trips'])==1 else assign[bus['trips'][0]];typ[i]=k
    occupancy={(n,c):0 for n in N for c in C};charges=[]
    for bus in sorted(buses,key=lambda b:a('b',b['trips'][-1])):
        i=bus['trips'][-1];k=bus['k'];c=bus['c'];X[i,a('finish',c),k].Start=1;Y[i,c].Start=1
        amount=a('D',k)-energy[i]+a('e_d',i,k)+a('e_end',i,c,k);duration=amount/a('sigma',k);earliest=a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda');found=False
        for st in [earliest]+[a('q',n) for n in N if a('q',n)>earliest]:
            en=st+duration;hours=[n for n in N if a('q',n)<en-1e-8 and a('q_next',n)>st+1e-8]
            if en>1440 or any(occupancy[n,c]>=d['charger_capacity'][c] for n in hours):continue
            n0=next(n for n in N if a('q',n)<=st<a('q_next',n));tau[i,c].Start=st-earliest;W[i,n0,c].Start=1;G[i,n0,c].Start=amount
            for n in hours:occupancy[n,c]+=1;V[i,n,c].Start=1
            charges.append([i,c,st,en]);found=True;break
        if not found:print('Warm charging could not fit',i,c,earliest,duration,flush=True);return
    for c in C:A[c].Start=max(occupancy[n,c] for n in N);Z[c].Start=int(A[c].Start>0)
    m.update();bad=[]
    for row in m.getConstrs():
        expr=m.getRow(row);v=sum(expr.getCoeff(q)*expr.getVar(q).Start for q in range(expr.size()));e=abs(v-row.RHS) if row.Sense=='=' else max(0,v-row.RHS) if row.Sense=='<' else max(0,row.RHS-v)
        if e>1e-5:bad.append((row.ConstrName,e))
    print('Warm124 buses',len(buses),'charges',len(charges),'violations',sorted(bad,key=lambda x:-x[1])[:15],flush=True)

def _check124(m,s):
    a=s['a'];d=s['d'];T=s['T'];K=s['K'];C=s['C'];X=s['X'];Y=s['Y'];G=s['G'];W=s['W'];B=s['B'];tau=s['tau'];TT=s['TT'];N=s['N'];errors=[];peak=0;business=[];schedule=[]
    for row in m.getConstrs():
        value=m.getRow(row).getValue();res=abs(value-row.RHS) if row.Sense=='=' else max(0,value-row.RHS) if row.Sense=='<' else max(0,row.RHS-value);peak=max(peak,res)
        if res>1e-5:errors.append([row.ConstrName,res])
    for v in m.getVars():
        res=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,res)
        if res>1e-5:errors.append([v.VarName,res])
    selected={(i,j,k) for (i,j,k),v in X.items() if v.X>.5};charges=[]
    for i in T:
        ins=[(j,k) for j in a('Tprime_i',i) for k in K if (j,i,k) in selected];outs=[(j,k) for j in a('Tf_i',i) for k in K if (i,j,k) in selected]
        if len(ins)!=1 or len(outs)!=1 or ins[0][1]!=outs[0][1]:business.append(['coverage_type',i]);continue
        k=ins[0][1];charge=[]
        if k not in a('K_i',i):business.append(['passenger_capacity',i])
        for c in C:
            if Y[i,c].X>.5:
                st=tau[i,c].X+a('b',i)+a('d',i)+a('t_end',i,c)+a('lambda');amount=sum(G[i,n,c].X for n in N);en=st+amount/a('sigma',k);charge=[c,st,en,amount];charges.append((i,c,st,en))
                if en>1440+1e-5:business.append(['horizon',i])
                if B[i].X-a('e_d',i,k)-a('e_end',i,c,k)+amount>a('D',k)+1e-5:business.append(['overcharge',i])
        j=outs[0][0]
        if j in T:
            c=charge[0] if charge else None;dead=a('t_end',i,c)+a('t_start',j,c)+tau[i,c].X if c else a('u',i,j);duration=charge[3]/a('sigma',k)+a('lambda') if charge else 0
            if a('b',i)+a('d',i)+dead+duration>a('b',j)+1e-5:business.append(['chronology',i,j])
            energy=a('e_d',i,k)+(a('e_end',i,c,k)+a('e_start',j,c,k) if c else a('e_u',i,j,k))
            if B[i].X-energy+(charge[3] if charge else 0)<B[j].X-1e-5:business.append(['energy',i,j])
        schedule.append({'trip_id':i,'bus_type':k,'predecessor':ins[0][0],'successor':j,'start_min':a('b',i),'duration_min':a('d',i),'battery_start_kwh':B[i].X,'charging_after':charge})
    for c in C:
        points=sorted({v for _,cc,st,en in charges if cc==c for v in [st,en]})
        for l,r in zip(points,points[1:]):
            mid=(l+r)/2;concurrent=sum(st<mid<en for _,cc,st,en in charges if cc==c)
            if concurrent>d['charger_capacity'][c]:business.append(['actual_overlap',c,mid,concurrent])
    obj=sum(a('l',k)*X[a('start',c),i,k].X for c in C for i in T for k in K)+a('Omega')*sum(v.X for v in Y.values())+sum(a('p',n,c)*G[i,n,c].X for i in T for n in N for c in C)
    for i in T:
        for k in K:obj+=sum(a('h',k,n) for n in N)*(sum(TT[i,j,k].X for j in a('T_i',i))+sum(a('d',i)*X[i,j,k].X for j in a('Tf_i',i))+sum(a('t_start',i,c)*X[a('start',c),i,k].X+a('t_end',i,c)*X[i,a('finish',c),k].X for c in C))
    obj+=sum(d['r1'][c]*s['Z'][c].X+d['r2'][c]*s['A'][c].X for c in C)
    return {'passed':not errors and not business and len(schedule)==237 and abs(obj-m.ObjVal)<1e-4,'max_residual':peak,'row_errors':errors[:20],'business_errors':business[:20],'covered_trips':len(schedule),'actual_charge_intervals':charges,'objective_error':abs(obj-m.ObjVal),'independent_objective':obj},schedule
