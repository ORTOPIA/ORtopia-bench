"""P183 complete source/units repair; current mathematical definition is adjacent 02.
Use --instance INPUT --output OUTPUT --time-limit SECONDS. Missing mathematical
data is reported explicitly; no placeholder objective or solution is returned.
"""
import argparse, json, math, pathlib
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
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
    if 'model_data' not in data:raise MissingInput('当前文件是简化两模式/5天绝对量数据，缺CES、偶数日序D=1..|D|、供应商总需求d_i、O/Z/Q/K/H及货重/空箱/价档端点/容器费参数；不能把逐日需求当供应商需求或虚构默认参数。')
    d=data['model_data'];L=need(d,'L');D=need(d,'D');M=need(d,'M');O=need(d,'O');Z=need(d,'Z');Q=need(d,'Q');K=need(d,'K');H=need(d,'H');nd=len(D)
    if nd==0 or nd%2 or D!=list(range(1,nd+1)):raise MissingInput('02的半周期索引要求非空偶数个连续编号日期1..|D|')
    if not {'FTL','CES','LTL'}.issubset(M):raise MissingInput('02引用FTL/CES/LTL三模式')
    fields={k:need(d,k) for k in ['CD','BpCES','BpCES_prev','Bp','Bp_next','A','CdR','CdI','uR','uI','SS','Qmin','d','Cap_GI','Cap_WK','fqp','Cap_h','Cap_L','Cap_WL','fwq','fSLC','omega_ec','Cap_K','omega_LTL','r','WeightLo','WeightHi','CESLo','CESHi']}
    def a(k,*ix):
        z=fields[k]
        for i in ix:z=lookup(z,i)
        return z
    m=make_model('P183_fixed02');v=m.addVars(L,M,vtype=GRB.BINARY,name='v');p=m.addVars(L,D,M,vtype=GRB.BINARY,name='p');q=m.addVars(L,D,M,lb=0,ub=1,name='q');gamma=m.addVars(L,vtype=GRB.BINARY,name='gamma');beta=m.addVars(L,O,vtype=GRB.BINARY,name='beta');tau=m.addVars(L,D,vtype=GRB.BINARY,name='tau');s=m.addVars(L,[0]+D,lb=0,name='s')
    n=m.addVars(L,D,lb=0,vtype=GRB.INTEGER,name='n');nec=m.addVars(L,D,lb=0,vtype=GRB.INTEGER,name='nec');nltl=m.addVars(D,Z,lb=0,vtype=GRB.INTEGER,name='nLTL')
    wb=m.addVars(Q,L,D,lb=0,name='wb');wec=m.addVars(Q,L,D,lb=0,name='wec');wc=m.addVars(K,L,D,lb=0,name='wCES');al=m.addVars(Q,L,D,vtype=GRB.BINARY,name='alpha');ae=m.addVars(Q,L,D,vtype=GRB.BINARY,name='alpha_ec');de=m.addVars(K,L,D,vtype=GRB.BINARY,name='delta')
    m.setObjective(gp.quicksum(a('CD',i)*(n[i,j]+nec[i,j]) for i in L for j in D)+gp.quicksum(a('BpCES',k)*de[k,i,j] for i in L for j in D for k in K)+gp.quicksum(a('Bp',i,b)*(wb[b,i,j]+wec[b,i,j]) for i in L for j in D for b in Q)+a('A')*gp.quicksum(p[i,j,mode] for mode in M for i in L for j in D)+nd*gp.quicksum((a('CdR',i)*a('uR',i,o)+a('CdI',i)*a('uI',i,o))*beta[i,o] for i in L for o in O))
    for i in L:
        m.addConstr(gp.quicksum(q[i,j,mode] for j in D for mode in M)==1,name=f'total_fraction_{i}')
        m.addConstr(gp.quicksum(v[i,mode] for mode in M)==1)
        m.addConstr(gp.quicksum(p[i,j,mode] for j in D for mode in M)<=1+nd*(1-gamma[i]))
        m.addConstr(gp.quicksum(q[i,j,'LTL'] for j in D[:nd//2])<=gp.quicksum(q[i,j+nd//2,'LTL'] for j in D[:nd//2])+gamma[i])
        m.addConstr(gp.quicksum(tau[i,j] for j in D)==gp.quicksum(o*beta[i,o] for o in O));m.addConstr(gp.quicksum(beta[i,o] for o in O)==1)
        for half in [D[:nd//2],D[nd//2:]]:m.addConstr(gp.quicksum(p[i,j,mode] for j in half for mode in M)>=1-gamma[i])
        for mode in M:m.addConstr(gp.quicksum(p[i,j,mode] for j in D)>=v[i,mode])
        for j in D:
            deliveries=gp.quicksum(q[i,j,mode] for mode in M)
            m.addConstr(gp.quicksum(q[i,jj,mode] for jj in range(1,j+1) for mode in M)+s[i,0]>=j/nd)
            m.addConstr(s[i,j]==s[i,j-1]+deliveries-1/nd+(a('SS',i) if j==1 else 0))
            m.addConstr(gp.quicksum(p[i,j,mode] for mode in M)<=1);m.addConstr(deliveries>=tau[i,j]/nd)
            for mode in M:
                m.addConstr(q[i,j,mode]<=p[i,j,mode]);m.addConstr(p[i,j,mode]<=v[i,mode])
                if mode in ['FTL','CES']:m.addConstr(q[i,j,mode]>=a('Qmin')/a('d',i)*p[i,j,mode])
                if j<=nd//2:
                    m.addConstr(p[i,j,mode]+gamma[i]>=p[i,j+nd//2,mode]);m.addConstr(p[i,j,mode]<=p[i,j+nd//2,mode]+gamma[i])
            m.addConstr(q[i,j,'LTL']>=p[i,j,'LTL']/nd)
            m.addConstr(q[i,j,'FTL']*a('d',i)<=a('Cap_L')*n[i,j]);m.addConstr(a('fwq',i)*q[i,j,'FTL']*a('d',i)<=a('Cap_WL')*n[i,j])
            m.addConstr(a('fSLC',i)*q[i,j,'FTL']*a('d',i)<=a('Cap_L')*nec[i,j]);m.addConstr(a('fSLC',i)*a('omega_ec',i)*q[i,j,'FTL']*a('d',i)<=a('Cap_WL')*nec[i,j])
            m.addConstr(a('fwq',i)*q[i,j,'CES']*a('d',i)<=a('Cap_K'))
            m.addConstr(a('fwq',i)*q[i,j,'LTL']*a('d',i)>=a('omega_LTL')*p[i,j,'LTL'])
            m.addConstr(gp.quicksum(al[b,i,j] for b in Q)==1);m.addConstr(gp.quicksum(wb[b,i,j] for b in Q)==a('fwq',i)*q[i,j,'LTL']*a('d',i))
            m.addConstr(gp.quicksum(ae[b,i,j] for b in Q)==1);m.addConstr(gp.quicksum(wec[b,i,j] for b in Q)==a('fSLC',i)*a('omega_ec',i)*q[i,j,'LTL']*a('d',i))
            for b in Q:
                m.addConstr(a('WeightLo',i,b)*al[b,i,j]<=wb[b,i,j]);m.addConstr(wb[b,i,j]<=a('WeightHi',i,b)*al[b,i,j])
                m.addConstr(a('WeightLo',i,b)*ae[b,i,j]<=wec[b,i,j]);m.addConstr(wec[b,i,j]<=a('WeightHi',i,b)*ae[b,i,j])
            m.addConstr(gp.quicksum(de[k,i,j] for k in K)==1);m.addConstr(gp.quicksum(wc[k,i,j] for k in K)==a('fwq',i)*q[i,j,'CES']*a('d',i))
            for k in K:m.addConstr(wc[k,i,j]<=a('CESHi',k)*de[k,i,j]);m.addConstr(a('CESLo',k)*de[k,i,j]<=wc[k,i,j])
    for j in D:
        m.addConstr(gp.quicksum(n[i,j] for i in L)+gp.quicksum(nltl[j,z] for z in Z)<=a('Cap_GI'));m.addConstr(gp.quicksum(p[i,j,'CES'] for i in L)<=a('Cap_WK'))
        for h in H:m.addConstr(gp.quicksum(a('fqp',h,i)*a('d',i)*s[i,j] for i in L)<=a('Cap_h',h))
        for z in Z:
            m.addConstr(gp.quicksum(a('r',i,z)*q[i,j,'LTL']*a('d',i) for i in L)<=a('Cap_L')*nltl[j,z])
            m.addConstr(gp.quicksum(a('r',i,z)*a('fwq',i)*q[i,j,'LTL']*a('d',i) for i in L)<=a('Cap_WL')*nltl[j,z])
    def check_selected_tex(values=None, objective_value=None):
        # Re-evaluate the selected TeX equations from data and variable values,
        # independently of the Gurobi constraint matrix.
        def value(var):
            return float(var.X if values is None else values[var.VarName])
        errors=[];groups={};peak=0.0
        def test(group,lhs,rhs,sense='='):
            nonlocal peak
            groups[group]=groups.get(group,0)+1
            violation=abs(lhs-rhs) if sense=='=' else max(0.,lhs-rhs) if sense=='<' else max(0.,rhs-lhs)
            peak=max(peak,violation)
            if not math.isfinite(lhs) or not math.isfinite(rhs) or violation>1e-5:
                errors.append({'group':group,'lhs':lhs,'rhs':rhs,'violation':violation})
        for var in m.getVars():
            test('variable_lower_domain',value(var),var.LB,'>')
            if var.UB<GRB.INFINITY:test('variable_upper_domain',value(var),var.UB,'<')
            if var.VType in ('B','I'):test('variable_integrality',value(var),round(value(var)))
        for i in L:
            test('demand_fraction',sum(value(q[i,j,mode]) for j in D for mode in M),1)
            test('mode_choice',sum(value(v[i,mode]) for mode in M),1)
            test('one_delivery_pattern',sum(value(p[i,j,mode]) for j in D for mode in M),1+nd*(1-value(gamma[i])),'<')
            test('half_period_ltl',sum(value(q[i,j,'LTL']) for j in D[:nd//2]),sum(value(q[i,j+nd//2,'LTL']) for j in D[:nd//2])+value(gamma[i]),'<')
            test('frequency_count',sum(value(tau[i,j]) for j in D),sum(o*value(beta[i,o]) for o in O))
            test('frequency_choice',sum(value(beta[i,o]) for o in O),1)
            for half in (D[:nd//2],D[nd//2:]):test('half_period_activity',sum(value(p[i,j,mode]) for j in half for mode in M),1-value(gamma[i]),'>')
            for mode in M:test('mode_used',sum(value(p[i,j,mode]) for j in D),value(v[i,mode]),'>')
            for j in D:
                delivered=sum(value(q[i,j,mode]) for mode in M)
                test('cumulative_inventory',value(s[i,0])+sum(value(q[i,jj,mode]) for jj in D if jj<=j for mode in M),j/nd,'>')
                test('inventory_recurrence',value(s[i,j]),value(s[i,j-1])+delivered-1/nd+(a('SS',i) if j==1 else 0))
                test('daily_mode',sum(value(p[i,j,mode]) for mode in M),1,'<')
                test('frequency_delivery',delivered,value(tau[i,j])/nd,'>')
                for mode in M:
                    test('quantity_indicator',value(q[i,j,mode]),value(p[i,j,mode]),'<');test('indicator_mode',value(p[i,j,mode]),value(v[i,mode]),'<')
                    lower=(a('Qmin')/a('d',i)) if mode in ('FTL','CES') else 1/nd
                    test('minimum_shipment',value(q[i,j,mode]),lower*value(p[i,j,mode]),'>')
                    if j<=nd//2:
                        test('cyclic_pattern_upper',value(p[i,j,mode])-value(p[i,j+nd//2,mode]),value(gamma[i]),'<')
                        test('cyclic_pattern_lower',value(p[i,j,mode])-value(p[i,j+nd//2,mode]),-value(gamma[i]),'>')
                volume=a('d',i)*value(q[i,j,'FTL'])
                test('ftl_volume',volume,a('Cap_L')*value(n[i,j]),'<');test('ftl_weight',a('fwq',i)*volume,a('Cap_WL')*value(n[i,j]),'<')
                test('empty_volume',a('fSLC',i)*volume,a('Cap_L')*value(nec[i,j]),'<');test('empty_weight',a('fSLC',i)*a('omega_ec',i)*volume,a('Cap_WL')*value(nec[i,j]),'<')
                test('ces_weight_capacity',a('fwq',i)*a('d',i)*value(q[i,j,'CES']),a('Cap_K'),'<')
                test('ltl_minimum_weight',a('fwq',i)*a('d',i)*value(q[i,j,'LTL']),a('omega_LTL')*value(p[i,j,'LTL']),'>')
                for prefix,ind,weights,mult in [('freight_class',al,wb,a('fwq',i)),('empty_class',ae,wec,a('fSLC',i)*a('omega_ec',i))]:
                    test(prefix+'_choice',sum(value(ind[b,i,j]) for b in Q),1)
                    test(prefix+'_weight',sum(value(weights[b,i,j]) for b in Q),mult*a('d',i)*value(q[i,j,'LTL']))
                    for b in Q:
                        test(prefix+'_lower',value(weights[b,i,j]),a('WeightLo',i,b)*value(ind[b,i,j]),'>');test(prefix+'_upper',value(weights[b,i,j]),a('WeightHi',i,b)*value(ind[b,i,j]),'<')
                test('ces_class_choice',sum(value(de[k,i,j]) for k in K),1)
                test('ces_class_weight',sum(value(wc[k,i,j]) for k in K),a('fwq',i)*a('d',i)*value(q[i,j,'CES']))
                for k in K:
                    test('ces_class_lower',value(wc[k,i,j]),a('CESLo',k)*value(de[k,i,j]),'>');test('ces_class_upper',value(wc[k,i,j]),a('CESHi',k)*value(de[k,i,j]),'<')
        for j in D:
            test('entrance_capacity',sum(value(n[i,j]) for i in L)+sum(value(nltl[j,z]) for z in Z),a('Cap_GI'),'<')
            test('ces_entrance_capacity',sum(value(p[i,j,'CES']) for i in L),a('Cap_WK'),'<')
            for h in H:test('storage_capacity',sum(a('fqp',h,i)*a('d',i)*value(s[i,j]) for i in L),a('Cap_h',h),'<')
            for z in Z:
                test('zone_volume',sum(a('r',i,z)*a('d',i)*value(q[i,j,'LTL']) for i in L),a('Cap_L')*value(nltl[j,z]),'<')
                test('zone_weight',sum(a('r',i,z)*a('fwq',i)*a('d',i)*value(q[i,j,'LTL']) for i in L),a('Cap_WL')*value(nltl[j,z]),'<')
        objective=sum(a('CD',i)*(value(n[i,j])+value(nec[i,j])) for i in L for j in D)+sum(a('BpCES',k)*value(de[k,i,j]) for i in L for j in D for k in K)+sum(a('Bp',i,b)*(value(wb[b,i,j])+value(wec[b,i,j])) for i in L for j in D for b in Q)+a('A')*sum(value(p[i,j,mode]) for i in L for j in D for mode in M)+nd*sum((a('CdR',i)*a('uR',i,o)+a('CdI',i)*a('uI',i,o))*value(beta[i,o]) for i in L for o in O)
        test('objective',objective,m.ObjVal if objective_value is None else objective_value)
        return {'passed':not errors,'constraint_groups':groups,'checked_constraints':sum(groups.values()),'max_absolute_violation':peak,'tolerance':1e-5,'violations':errors[:100],'objective_recomputed':objective,'scope':'All selected TeX constraint families and domains; initial stock remains a free nonnegative decision; no unprinted terminal condition added.'}
    m._check=check_selected_tex
    return m

def solve(data,time_limit=3600):
    if data.get("grouped_supplier_matrix"):
        from inbound_delivery import solve_inbound
        return solve_inbound(data,build_model,time_limit)
    m=build_model(data);m.Params.TimeLimit=time_limit;m.Params.FeasibilityTol=1e-8;m.Params.NumericFocus=1;checked_optimize(m)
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
        result["validation"] = m._check()
        result["coded_model_validation"] = m._full_constraint_validation
        if not result["validation"]["passed"]: raise ValueError("Selected TeX constraint check failed")
    return result
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except MissingInput as e: result={"status":"missing_input","objective_value":None,"error":str(e)}
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
