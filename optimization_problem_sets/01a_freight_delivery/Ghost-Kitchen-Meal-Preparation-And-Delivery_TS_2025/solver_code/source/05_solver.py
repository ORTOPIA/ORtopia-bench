"""Original scenario MILP with nonanticipative first-period start commitments on the reviewed finite family."""
import argparse,hashlib,json,math,time
from fractions import Fraction
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
from case_domain import setup
def encode(x):return (json.dumps(x,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode()
def need(ok,reason):
    if not ok:raise ValueError(reason)
def q8(v):
    a=Fraction(str(v))*8;need(a.denominator==1,'Time is outside the fixed dyadic family');return a.numerator
def make(data):
    setup(data)
    S=data['sets'];A=data['orders'];C=tuple(S['cooks']);V=tuple(S['vehicles']);T=data['operation_horizon'];Tc=q8(data['capture_horizon'])
    periods=range(2,T+1);all_periods=range(1,T+1)
    cfor={i:data['resources']['cooks_by_food_type'][A['food_type'][i]][0] for i in S['orders']}
    rel={i:q8(v) for i,v in A['placement_time'].items()};tau=q8(data['delivery_promise'])
    tr={i:{j:q8(v) for j,v in line.items()} for i,line in data['travel_times'].items()}
    tree=[(tuple(h['orders']),Fraction(h['probability']['numerator'],h['probability']['denominator'])) for h in data['stochastic_information']['histories']]
    denom=math.lcm(*(p.denominator for _,p in tree));need(8*denom*12*max(map(lambda h:len(h[0]),tree))<2**52,'integer objective exceeds binary64 bound')
    m=gp.Model('ghost_kitchen_integrated_policy');m.ModelSense=GRB.MINIMIZE
    qsum=gp.quicksum; total=gp.LinExpr();couple={};families={};blocks=[]
    def row(lhs,tag,suffix):
        families[tag]=families.get(tag,0)+1
        return m.addConstr(lhs,name=tag+'_'+suffix)
    def B(n,lb=0,ub=1):return m.addVar(vtype=GRB.BINARY,lb=lb,ub=ub,name=n)
    for k,(p,prob) in enumerate(tree):
        h=tuple(i for i in p if rel[i]<8)
        if h not in couple:
            F={i:B(f'first_g{k}_{i}') for i in h}
            for c in C:row(qsum(F[i] for i in h if cfor[i]==c)<=1,'early_A3',f'g{k}_{c}')
            couple[h]=F
        first=couple[h];suf=lambda *xs:'_'.join([str(k),*map(str,xs)])
        z={(i,c,t):B('z_'+suf(i,c,t),ub=int(c==cfor[i])) for i in p for c in C for t in periods}
        y={(i,v,t):B('y_'+suf(i,v,t)) for i in p for v in V for t in periods}
        arcs={(i,j,t):B('q_'+suf(i,j,t)) for i in p for j in p for t in periods}
        arr={i:m.addVar(lb=Tc,ub=8*T,name='a8_'+suf(i)) for i in p}
        ret={(v,t):m.addVar(lb=Tc,ub=8*T,name='r8_'+suf(v,t)) for v in V for t in periods}
        def zz(i,c,t):return (first.get(i,0) if c==cfor[i] else 0) if t==1 else z[i,c,t]
        def yy(i,v,t):return 0 if t==1 else y[i,v,t]
        for i in p:
            c=cfor[i]
            row(qsum(yy(i,v,t) for v in V for t in all_periods if 8*t>=rel[i])==1,'A1',suf(i))
            row(qsum(zz(i,c,t) for t in all_periods if 8*t>=rel[i])==1,'A2',suf(i))
            disp=qsum(8*t*yy(i,v,t) for v in V for t in all_periods)
            comp=qsum(8*(t+1)*zz(i,c,t) for t in all_periods)
            row(comp<=disp,'A4_grouped',suf(i));row(arr[i]-comp<=q8(data['freshness'][A['food_type'][i]]),'A5',suf(i))
            for t in periods:
                row(qsum(y[i,v,t] for v in V)==zz(i,c,t-1),'implied_dispatch_after_unit_preparation',suf(i,t))
                for v in V:
                    row((y[i,v,t]-1)*8*T+arr[i]+tr[i]['0']<=ret[v,t],'A6',suf(i,v,t))
                    row(8*t*y[i,v,t]+tr['0'][i]<=arr[i],'A12',suf(i,v,t))
                    for u in range(2,t):row(ret[v,u]<=8*t*y[i,v,t]+8*T*(1-y[i,v,t]),'A7',suf(i,v,u,t))
                for u in range(2,t):
                    row(qsum(8*(u+1)*zz(j,c,u) for j in p if cfor[j]==c)<=8*T+8*(t-T)*zz(i,c,t),'A13',suf(i,c,u,t))
            for v in V:
                for t in periods:
                    weight=int(prob*denom)*max(0,8*t-rel[i]-tau)
                    total+=weight*y[i,v,t]
        for t in periods:
            for c in C:row(qsum(zz(i,c,t) for i in p if cfor[i]==c)<=1,'A3',suf(c,t))
            adjacency=qsum(arcs[j,i,t] for i in p for j in p if i!=j)
            for v in V:
                load=qsum(y[i,v,t] for i in p)
                row(load<=data['vehicle_capacity'],'A8',suf(v,t));row(load-1<=adjacency,'A9',suf(v,t))
                # Valid resource interval inequality derived from A6, A7, A9, A10 and A12.
                row(qsum(y[i,v,u] for i in p for u in range(2,t+1) if 8*u+tr['0'][i]+tr[i]['0']>8*t)<=1,'implied_vehicle_use',suf(v,t))
            for i in p:
                for j in p:
                    for v in V:row(2*arcs[j,i,t]<=y[i,v,t]+y[j,v,t],'A10',suf(i,j,v,t))
                    if i!=j:row((arcs[i,j,t]-1)*8*T+tr[i][j]<=arr[j]-arr[i],'A11',suf(i,j,t))
        blocks.append((p,prob,h,z,y,arr,ret,arcs))
    val=m.addVar(lb=0,name='expected_equation_5');row((8*denom)*val==total,'expected_cost','all_histories');m.setObjective(val,GRB.MINIMIZE);m.update()
    return m,blocks,couple,C,V,periods,families,rel,tau,denom
def fold_histories(data):
    """Exact extensive-form aggregation. Recourse groups have identical original
    row coefficients and costs under a relabeling and the very same early orders.
    Conditional recourse minima are identical for every common early decision.
    """
    travel=data['travel_times'];attr=data['orders'];ids=data['sets']['orders']
    assert data['depot_id']=='0' and data['vehicle_capacity']==1 and travel['encoding']=='separate_directed_depot_legs'
    assert travel['diagonal']==0 and 0<travel['distinct_customer_travel']<=1
    assert ids and len(ids)==len(set(ids)) and all(set(r)==set(ids) for r in attr.values())
    assert all(set(travel[f])==set(ids) for f in ('outbound','inbound'))
    groups={};mapping={}
    for i in ids:
        release=attr['placement_time'][i];food=attr['food_type'][i]
        assert attr['preparation_time'][i]==1 and food in data['sets']['food_types']
        # Keep each action-relevant early observation individually recognizable.
        sig=(i if release<1 else None,release,food,travel['outbound'][i],travel['inbound'][i])
        mapping[i]=groups.setdefault(sig,i)
    masses={};histories=set();positions=0
    for h in data['stochastic_information']['histories']:
        path=tuple(h['orders']);key=tuple(mapping[i] for i in path);t=[attr['placement_time'][i] for i in path]
        assert path not in histories and all(u<v for u,v in zip(t,t[1:])) and len(key)==len(set(key))
        histories.add(path);prob=Fraction(h['probability']['numerator'],h['probability']['denominator']);assert prob>0
        masses[key]=masses.get(key,0)+prob;positions+=len(path)
    assert sum(masses.values())==1 and all(not h or h[:-1] in histories for h in histories)
    reps=list(groups.values());nodes=['0']+reps
    def time_between(i,j):
        if i==j:return travel['diagonal']
        if i=='0':return travel['outbound'][j]
        if j=='0':return travel['inbound'][i]
        return travel['distinct_customer_travel']
    folded=dict(data,source_family='equivalent_meal_histories',sets=dict(data['sets'],orders=reps),
                orders={f:{i:s[i] for i in reps} for f,s in attr.items()},
                stochastic_information={'histories':[{'orders':list(path),'probability':{'numerator':q.numerator,'denominator':q.denominator}} for path,q in masses.items()]},
                travel_times={i:{j:time_between(i,j) for j in nodes} for i in nodes})
    return folded,mapping,positions


def run_wide(inp,out,limit,only=False):
    import tempfile
    start=time.monotonic();d=json.loads(inp.read_bytes())
    compact,mapping,positions=fold_histories(d)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        f=Path(tmp)/'instance.json';v=Path(tmp)/'solution.json'
        f.write_bytes(encode(compact))
        remaining=limit-(time.monotonic()-start)
        if remaining<=0:raise TimeoutError('Instance budget exhausted')
        run(f,v,remaining,only)
        r=json.loads(v.read_bytes())
        # The compact LP and the provenance of the common recourse plan remain
        # inspectable at the same public entry point as the original generator.
        import shutil
        shutil.copyfile(v.with_suffix('.lp'),out.with_suffix('.lp'))
    r['solver_metadata'].update(input_sha256=hashlib.sha256(inp.read_bytes()).hexdigest(),
       original_history_count=len(d['stochastic_information']['histories']),equivalent_history_count=len(compact['stochastic_information']['histories']),
       source_variables_lower_bound=positions*(d['operation_horizon']-1)*len(d['sets']['vehicles']),
       source_constraints_lower_bound=positions*(d['operation_horizon']-1)*len(d['sets']['vehicles']))
    r['variables']['address_to_representative']=mapping
    r['runtime_seconds']=time.monotonic()-start
    out.write_text(json.dumps(r,separators=(',',':')),encoding='utf8')


def run(inp,out,limit,only=False):
    start=time.perf_counter();data=json.loads(inp.read_bytes());name=data['metadata']['instance_id'];need(0<limit<=3600,'cumulative upper limit 3600')
    if data.get('source_family')=='one_kitchen_two_late_order_banks':return run_wide(inp,out,limit,only)
    model,blocks,first,C,V,periods,families,rel,tau,denom=make(data)
    model.Params.TimeLimit=limit;model.Params.Threads=1;model.Params.FeasibilityTol=1e-9;model.Params.IntFeasTol=1e-9;model.Params.OptimalityTol=1e-9;model.Params.MIPGap=0;model.Params.MIPGapAbs=0
    model.update();out.parent.mkdir(parents=True,exist_ok=True);lp=out.with_suffix('.lp');model.write(str(lp))
    meta={'method':'Gurobi extensive-form conditional ghost-kitchen MDP with shared actual commitment, source rows A1–A21 and exact rational all-history verification','source_scope':'Finite two-wave, unit-preparation participation domain with complete prefix/stop law','guarded_time_limit':limit,'threads':1,'row_count':model.NumConstrs,'column_count':model.NumVars,'nonzeros':model.NumNZs,'row_families':families,'lp_sha256':hashlib.sha256(lp.read_bytes()).hexdigest(),'input_sha256':hashlib.sha256(inp.read_bytes()).hexdigest(),'objective_integer_denominator':8*denom,'projected_rows':'A14 no current period <= placement. A15 only possible historical y at period 1 fixed zero. A16 actual first-period starts identified by shared variables. A17-A21 binary/continuous domains; incompatible A17 zero chosen as mathematically equivalent representatives.'}
    status='VALIDATED';objective=None;gap=None;variables={}
    if not only:
        model.optimize();status={GRB.OPTIMAL:'OPTIMAL',GRB.TIME_LIMIT:'TIME_LIMIT',GRB.INFEASIBLE:'INFEASIBLE',GRB.INF_OR_UNBD:'INF_OR_UNBD',GRB.UNBOUNDED:'UNBOUNDED',GRB.INTERRUPTED:'INTERRUPTED'}.get(model.Status,'UNKNOWN')
        meta.update(raw_status=model.Status,native_runtime=model.Runtime,sol_count=model.SolCount,solver_reported_best_bound=float(model.ObjBound) if abs(model.ObjBound)<1e90 else None)
        if model.SolCount:
            objective=float(model.ObjVal);gap=float(model.MIPGap);plans=[];exact=Fraction(0)
            for p,prob,h,z,y,a,r,q in blocks:
                starts={};trips={}
                for i in p:
                    picks=[(c,t) for c in C for t in periods if z[i,c,t].X>.5]
                    if i in first[h] and first[h][i].X>.5:picks.append((data['resources']['cooks_by_food_type'][data['orders']['food_type'][i]][0],1))
                    sends=[(v,t) for v in V for t in periods if y[i,v,t].X>.5]
                    need(len(picks)==1 and len(sends)==1,'ambiguous native selected indicators')
                    starts[i]=picks[0];trips[i]=sends[0]
                need(all(qv.X<.5 for qv in q.values()),'A10 singleton implication violated')
                term=sum(max(0,8*d-rel[i]-tau) for i,(v,d) in trips.items());exact+=prob*term/8
                plans.append({'orders':p,'probability':str(prob),'start_cook_and_period':starts,'dispatch_vehicle_and_period':trips,'native_arrivals_eighths':{i:a[i].X for i in p},'native_returns_eighths':{v:[r[v,t].X for t in periods] for v in V},'terminal_cost':str(Fraction(term,8))})
            need(abs(float(exact)-objective)<=1e-6,'objective disagrees with raw integer schedule')
            variables={'exact_incumbent_objective':str(exact),'common_period_one_starts':{'|'.join(h) or '(empty)':[i for i,n in d.items() if n.X>.5] for h,d in first.items()},'observed_histories_and_plans':plans}
    meta.update(raw_status=model.Status,optimization_calls=int(not only));model.dispose();out.write_bytes(encode(dict(instance_id=name,status=status,objective_value=objective,variables=variables,runtime_seconds=time.perf_counter()-start,mip_gap=gap,solver_metadata=meta,error=None)))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--time-limit',type=float,required=True);p.add_argument('--validate-only',action='store_true');a=p.parse_args()
    if not 0 < a.time_limit <= 3600:
        raise ValueError('Expected a positive time limit of at most 3600 seconds')
    run(a.instance, a.output, a.time_limit, a.validate_only)
