"""Native Bellman LP for the fixed finite-observation routing interpretation."""
import argparse
import hashlib
import json
import time
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
from finite_graph import graph,integer_row


def encode(obj):
    return (json.dumps(obj,indent=2,ensure_ascii=False,allow_nan=False)+"\n").encode("utf-8")


def road_types(primary):
    from fractions import Fraction
    from collections import defaultdict
    region=primary['service_region'];law=primary['request_law']
    assert region['kind']=='finite_star_road_network' and primary['travel_time']=={'kind':'star_shortest_path','diagonal':0,'hub':'depot'}
    assert primary['early_customers']==[{'id':'mandatory'}] and primary['depot']=={'id':'depot'}
    assert law['kind']=='finite_trajectory_pmf_by_address_pair' and law['one_request_per_region'] is True and law['time']==region['mandatory_spoke_length']==1
    assert type(primary['working_day_duration']) is int and type(primary['base_wait_duration']) is int and primary['base_wait_duration']>0
    weights=[];n=1
    for side in ('first','second'):
        lengths=region[side+'_region_spoke_lengths'];freq=law[side+'_region_frequencies'];assert len(freq)==len(lengths) and lengths
        group=defaultdict(int)
        for distance,weight in zip(lengths,freq):
            assert type(distance) is int and distance>0 and type(weight) is int and weight>0
            group[distance]+=weight
        weights.append(group);n*=len(lengths)
    names={'depot':0,'mandatory':1}
    for prefix,groups in zip(('F','G'),weights):
        names.update({prefix+str(distance):distance for distance in sorted(groups)})
    ids=list(names);depot=lambda i:{'id':i}
    dense={i:{j:(0 if i==j else names[i]+names[j]) for j in ids} for i in ids}
    total=sum(weights[0].values())*sum(weights[1].values())
    rows=[{'probability':str(Fraction(wa*wb,total)),'requests':[{'time':1,'location':depot('F'+str(a))},{'time':1,'location':depot('G'+str(b))}]}
         for a,wa in sorted(weights[0].items()) for b,wb in sorted(weights[1].items())]
    return {'metadata':primary['metadata'],'service_region':{'kind':'finite','locations':ids},
      'depot':depot('depot'),'working_day_duration':primary['working_day_duration'],'early_customers':[depot('mandatory')],
      'base_wait_duration':primary['base_wait_duration'],'travel_time':{'kind':'table','values':dense},
      'request_law':{'kind':'finite_trajectory_pmf','trajectories':rows}},n


def run_road(inp,out,limit,only=False):
    import tempfile
    import shutil
    start=time.monotonic();raw=inp.read_bytes();primary=json.loads(raw);compact,n=road_types(primary)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        f=Path(tmp)/'instance.json';v=Path(tmp)/'solution.json';f.write_bytes(encode(compact))
        remaining=limit-(time.monotonic()-start)
        if remaining<=0:raise TimeoutError('Instance budget exhausted')
        run(f,v,remaining,only);result=json.loads(v.read_bytes())
        for extra in v.parent.glob('*.lp'):shutil.copyfile(extra,out.with_suffix('.lp'))
    meta=result['solver_metadata'];meta['input_sha256']=hashlib.sha256(raw).hexdigest()
    meta.update(original_distinct_observed_states=n,original_minimum_action_rows=n,road_type_ids=compact['service_region']['locations'])
    if not only:
        # Distinct actual addresses all have their own observed states. Retain
        # their exact conditional values as one digit per address-pair row.
        addresses=primary['service_region'];f=addresses['first_region_spoke_lengths'];g=addresses['second_region_spoke_lengths'];ids=meta['road_type_ids']
        policies={tuple(row['state'][4]):round(row['value']) for row in result['variables']['policy'] if row['state'][:3]==[1,1,1]}
        fs={x:ids.index('F'+str(x)) for x in set(f)};gs={x:ids.index('G'+str(x)) for x in set(g)}
        patterns={x:''.join(str(policies[(fs[x],gs[y])]) for y in g) for x in fs}
        result['variables']['actual_observed_values_by_first_and_second_address']=[patterns[x] for x in f]
    result['runtime_seconds']=time.monotonic()-start;out.write_text(json.dumps(result,separators=(',',':')),encoding='utf8')


def run(instance,output,time_limit,validate_only=False):
    if not 0<time_limit<=3600:raise ValueError("Expected a positive allowance up to 3600 s")
    start=time.perf_counter()
    primary=json.loads(instance.read_bytes())
    if primary.get('source_family')=='one_vehicle_two_address_regions':return run_road(instance,output,time_limit,validate_only)
    states,edges=graph(primary)
    model=gp.Model("finite_routing_Bellman")
    model.Params.TimeLimit=time_limit
    model.Params.Threads=1
    model.Params.FeasibilityTol=1e-9
    model.Params.OptimalityTol=1e-9
    model.ModelSense=GRB.MINIMIZE
    v=[model.addVar(lb=0.0,name=f"V_{s}") for s in range(len(states))]
    model.setObjectiveN(v[0],0,priority=2,weight=1.0,abstol=0.0,reltol=0.0,name="initial_value")
    model.setObjectiveN(gp.quicksum(v),1,priority=1,weight=1.0,abstol=0.0,reltol=0.0,name="all_state_values")
    rows=[]
    for s,actions in enumerate(edges):
        for a,(option,children) in enumerate(actions):
            coeff,rhs=integer_row(s,option,children)
            expr=gp.LinExpr(list(coeff.values()),[v[j] for j in coeff])
            con=model.addConstr(expr>=rhs,name=f"B_{s}_{a}")
            rows.append((con,coeff,rhs))
    model.update()
    for index,priority in ((0,2),(1,1)):
        model.Params.ObjNumber=index
        if (model.ObjNPriority!=priority or model.ObjNWeight!=1 or model.ObjNAbsTol!=0 or model.ObjNRelTol!=0
            or any(z.ObjN!=int(index==1 or i==0) for i,z in enumerate(v))):
            raise ValueError("Actual native objective differs")
    model.Params.ObjNumber=0
    compiled=[]
    for con,coeff,rhs in rows:
        actual=model.getRow(con)
        native={actual.getVar(k).index:actual.getCoeff(k) for k in range(actual.size())}
        if native!=coeff or con.Sense!=">" or con.RHS!=rhs:
            raise ValueError("Actual Gurobi matrix or RHS differs from rational specification")
        compiled.append([con.ConstrName,sorted(coeff.items()),rhs])
    matrix_hash=hashlib.sha256(encode(compiled)).hexdigest()
    output.parent.mkdir(parents=True,exist_ok=True)
    matrix_file=output.with_suffix(".lp")
    model.write(str(matrix_file))
    m=dict(method="Gurobi lexicographic finite-state Bellman linear program",
        exact_conditional_family=True,applicability="fixed independent finite trajectories; carry wait acceptances; services on departure; first empty-depot return terminal",
        mathematical_scope="specified finite interpretation",gurobi_version=list(gp.gurobi.version()),objective_native="initial_state_value",
        row_count=model.NumConstrs,column_count=model.NumVars,nonzero_count=model.NumNZs,
        integer_matrix_sha256=matrix_hash,exported_lp_sha256=hashlib.sha256(matrix_file.read_bytes()).hexdigest(),
        input_sha256=hashlib.sha256(instance.read_bytes()).hexdigest())
    if validate_only:
        m.update(raw_status=int(model.Status),optimization_calls=0,all_rows_checked=True,both_objectives_checked=True)
        model.dispose()
        output.write_bytes(encode(dict(instance_id=primary["metadata"]["instance_id"],status="VALIDATED",
            objective_value=None,variables={},runtime_seconds=time.perf_counter()-start,mip_gap=None,solver_metadata=m,error=None)))
        return
    model.optimize()
    status=int(model.Status)
    count=int(model.SolCount)
    names=("LOADED","OPTIMAL","INFEASIBLE","INF_OR_UNBD","UNBOUNDED","CUTOFF","ITERATION_LIMIT","NODE_LIMIT",
           "TIME_LIMIT","SOLUTION_LIMIT","INTERRUPTED","NUMERIC","SUBOPTIMAL","INPROGRESS","USER_OBJ_LIMIT",
           "WORK_LIMIT","MEM_LIMIT")
    status_name=next((n for n in names if getattr(GRB,n,None)==status),f"STATUS_{status}")
    m.update(raw_status=status,native_status=status,sol_count=count,native_runtime_seconds=model.Runtime)
    variables={};objective=None
    if count:
        for field,attr in (("constr_vio","ConstrVio"),("bound_vio","BoundVio"),("int_vio","IntVio")):
            try:m[field]=float(model.getAttr(attr))
            except (gp.GurobiError,AttributeError):pass
        prices=[float(x.X) for x in v]
        objective=float(model.ObjVal)
        if abs(prices[0]-objective)>1e-7:
            raise ArithmeticError("Native objective does not equal the root-state variable")
        policy=[]
        largest=0.0
        for i,actions in enumerate(edges):
            scores=[]
            for action,children in actions:
                score=len(action[0])+sum(float(p)*prices[child] for child,p in children)
                scores.append((action,score))
            maximum=max(x for _,x in scores)
            largest=max(largest,abs(maximum-prices[i]))
            choice=min(action for action,x in scores if x==maximum)
            policy.append(dict(state=states[i],value=prices[i],decision=choice,
                            actions=[dict(accepted=a,destination=j,q_value=x) for (a,j),x in scores]))
        m.update(largest_bellman_residual=largest,root_native_value=prices[0])
        variables=dict(policy=policy)
    model.dispose()
    result=dict(instance_id=primary["metadata"]["instance_id"],status=status_name,objective_value=objective,
                runtime_seconds=time.perf_counter()-start,mip_gap=None,variables=variables,solver_metadata=m,error=None)
    output.write_bytes(encode(result))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--instance",required=True,type=Path)
    cli.add_argument("--output",required=True,type=Path)
    cli.add_argument("--time-limit",required=True,type=float)
    cli.add_argument("--validate-only",action="store_true")
    args=cli.parse_args()
    if not 0 < args.time_limit <= 3600:
        raise ValueError('Expected a positive time limit of at most 3600 seconds')
    run(args.instance, args.output, args.time_limit, args.validate_only)
