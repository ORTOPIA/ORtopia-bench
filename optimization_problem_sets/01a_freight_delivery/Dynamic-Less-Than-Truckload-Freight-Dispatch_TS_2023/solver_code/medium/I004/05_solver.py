"""Finite DFRP Bellman LP with a rational fixed-point certificate for every state."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from math import lcm
from pathlib import Path
import time
import gurobipy as gp
from gurobipy import GRB
import scoped_core as core


def encode(record):
    return (json.dumps(record,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode()


def construct(data):
    n,T=data["n"],data["T"]
    if type(n) is not int or type(T) is not int or not (3 <= n <= 5 and 2 <= T <= 4):raise ValueError("Unsupported finite benchmark dimensions")
    coords=[(i,d,l) for i in range(n) for d in range(n) if i!=d for l in range(T)]
    index={coord:k for k,coord in enumerate(coords)}
    cap,dist,travel=core.distances(n,T,data["moves"])
    plans=core.read_plans(data,n,T,cap)
    law,release=core.read_laws(data["demand"],n,T,coords,index)
    gamma=core.rational(data["gamma"])
    if not (data["mode"]=="explicit_completion_v1" and 0<gamma<1):raise ValueError("Invalid method or discount")
    params=[core.rational(data[k]) for k in ("beta","c_late","c_out")]
    if min(params)<0:raise ValueError("Negative benchmark economic coefficient")
    tolerance=core.integer(data["p"],1,1000)
    states,actions,mixture=core.close_states(T,coords,index,plans,law,release,travel,dist,tolerance,*params)
    unpack=[]
    for day,inventory in states:
        unpack.append((day,tuple((*coord,x) for coord,x in zip(coords,inventory) if x)))
    root=unpack.index((0,tuple(sorted(map(tuple,data["initial_observed"])))))
    if root not in {k for k,mass in mixture if mass>0}:raise ValueError("S0 is outside day-zero support")
    return unpack,actions,root,gamma


def calendar_state_space(data):
    import numpy as np
    from fractions import Fraction as F
    from physical import network
    T=data['T'];dem=data['demand'];S=next((q for q,d in enumerate(dem) if len(d)==1),T)
    if data['mode']!='explicit_completion_v1' or data['n']!=3 or len(dem)!=T or not 1<=S<=T or S>20:raise ValueError('invalid finite dispatch calendar')
    opts={(i,d):(j,k) for i,d,j,k in data['options']}
    if len(opts)!=6 or any(i==d or len({i,j,k})!=3 for (i,d),(j,k) in opts.items()) or 2 not in opts[0,2]:raise ValueError('invalid physical route options')
    cap,dl,dt=network(data)
    if {(q,j,c) for (q,i,j),c in cap.items() if i==0}!={(T-1,2,1)} or data['p']!=T or F(data['gamma'])!=F(1,2):raise ValueError('calendar or discount invalid')
    for q,d in enumerate(dem):
        if d!=([['1/2',[]],['1/2',[[0,2,q,1]]]] if q<S else [[1,[]]]):raise ValueError('incomplete arrival law')
    plans=[[[]] for _ in range(T)];plans[-1].extend([[[0,2,2,q,1]] for q in range(S)])
    if data['plans']!=plans or data['initial_observed']!=[[0,2,0,1]]:raise ValueError('dispatch actions or observed state differ')
    for q in range(T):
        for release in range(min(q+1,S)):
            age=q-release
            if (age+dt[(q+1)%T,0,2]>=T)!=(q==T-1):raise ValueError('incorrect outsourcing transition')
    beta,late,out=map(F,[data[k] for k in ('beta','c_late','c_out')]);penalty=out*dl[0,2]
    benefits=[beta-late*(T-1-e)+penalty for e in range(S)]
    if min(beta,late,out)<0 or penalty.denominator!=1 or any(x.denominator!=1 for x in benefits):raise ValueError('nonintegral calendar rewards')
    sizes=[1<<min(q+1,S) for q in range(T)];starts=np.cumsum([0]+sizes,dtype=np.int32)
    return S,T,sizes,starts,int(penalty),list(map(int,benefits))


def calendar_bellman_table(data, raw, only):
    import base64, zlib, hashlib
    import numpy as np
    from fractions import Fraction
    S,T,sizes,starts,cost,benefit=calendar_state_space(data)
    end=sizes[-1]
    masks=np.arange(end,dtype=np.int32)
    loads=np.zeros(end,dtype=np.int16)
    for bit in range(S):
        loads+=(masks>>bit)&1
    payoff=-cost*loads.astype(np.int32)
    best=payoff.copy()
    choice=np.full(end,-1,dtype='i1')
    for bit,gain in enumerate(benefit):
        improve=((masks&(1<<bit))!=0)&(payoff+gain>best)
        choice[improve]=bit
        best[improve]=payoff[improve]+gain
    gamma=Fraction(1,2)
    fresh=gamma**(T-1)*Fraction(int(best.sum()),end)/(1-gamma**T)
    initial=gamma**(T-1)*Fraction(int(best[1::2].sum()),end//2)+gamma**T*fresh
    n=int(starts[-1])
    meta=dict(variables=n,constraints=n+S*(end//2),method='full regenerative Bellman backward induction with exact initial-value certificate',input_sha256=hashlib.sha256(raw).hexdigest(),realized_inventory_actions=end-1)
    if only:return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',solver_metadata=meta)
    values=np.empty(n,dtype='<f8')
    values[starts[-2]:]=best+float(gamma*fresh)
    for q in reversed(range(T-1)):
        current=values[starts[q]:starts[q+1]]
        following=values[starts[q+1]:starts[q+2]]
        if len(following)==len(current):
            current[:]=.5*following
        else:
            current[:]=.25*(following[:len(current)]+following[len(current):])
    if abs(values[1]-float(initial))>1e-9:raise ArithmeticError('initial conditional expectation differs')
    def encode_column(column):
        return base64.b64encode(zlib.compress(column.tobytes())).decode('ascii')
    return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=float(initial),
                variables=dict(encoding='observed_day_inventory_mask_binary64',state_values=encode_column(values),
                               last_day_policy=encode_column(choice),exact_initial_value=str(initial)),
                solver_metadata=meta,mip_gap=0.,error=None)


def solve_calendar(data,raw,limit,only):
    if data['metadata']['size']=='medium' or sum(len(outcomes)>1 for outcomes in data['demand'])==20:
        return calendar_bellman_table(data,raw,only)
    import base64,zlib,math
    import numpy as np
    from scipy.sparse import coo_array
    started=time.monotonic();S,T,sizes,starts,cost,benefit=calendar_state_space(data)
    n=int(starts[-1]);last=sizes[-1];masks=np.arange(last,dtype=np.int32);load=np.zeros(last,dtype=np.int16)
    for e in range(S):load+=(masks>>e)&1
    reward=-cost*load.astype(np.int32);best=reward.copy();policy=np.full(last,-1,dtype=np.int8)
    for e,extra in enumerate(benefit):
        take=((masks>>e)&1).astype(bool)&(reward+extra>best);best[take]=reward[take]+extra;policy[take]=e
    # Exact expected initial value of the regenerative calendar.
    gamma=F(1,2);cycle=gamma**(T-1)*F(int(best.sum()),last)/(1-gamma**T)
    root=gamma**(T-1)*F(int(best[1::2].sum()),last//2)+gamma**T*cycle
    nr=n+S*(last//2);blocks=[];col=[];coef=[];rhs=np.zeros(nr);cb=np.zeros(nr,dtype=np.int32)
    def add(row,idx,c):
        blocks.append(row);col.append(np.broadcast_to(idx,row.shape));coef.append(np.broadcast_to(float(c),row.shape))
    for q,size in enumerate(sizes):
        off=starts[q];cur=off+np.arange(size,dtype=np.int32)
        if q<T-1:
            stochastic=q+1<S
            following=starts[q+1]+np.arange(size,dtype=np.int32)
            add(cur,cur,4 if stochastic else 2);add(cur,following,-1)
            if stochastic:add(cur,following+size,-1)
            cb[cur]=-1
        else:
            add(cur,cur,4);add(cur,0,-1);add(cur,1,-1);rhs[cur]=4*reward;cb[cur[policy<0]]=-1
    offset=n
    for e,extra in enumerate(benefit):
        avail=masks[(masks&(1<<e))!=0];idx=np.arange(offset,offset+len(avail),dtype=np.int32);offset+=len(avail)
        add(idx,starts[T-1]+avail,4);add(idx,0,-1);add(idx,1,-1);rhs[idx]=4*(reward[avail]+extra);cb[idx[policy[avail]==e]]=-1
    mat=coo_array((np.concatenate(coef),(np.concatenate(blocks),np.concatenate(col))),shape=(nr,n)).tocsc();del blocks,col,coef
    obj=np.zeros(n);obj[1]=1.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=n,numconstrs=nr,obj=obj,lb=np.full(n,-GRB.INFINITY),rhs=rhs,
                sense=np.full(nr,b'>',dtype='S1'),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs
            variables=model.getVars();model.setObjectiveN(variables[1],0,priority=2,abstol=0.,reltol=0.,name='observed_initial_state');model.setObjectiveN(gp.LinExpr(np.ones(n),variables),1,priority=1,abstol=0.,reltol=0.,name='all_states');del variables
            model.update();meta=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,objective_count=model.NumObj,method='original discounted Bellman LP with fixed-state and all-state objectives',input_sha256=hashlib.sha256(raw).hexdigest())
            if only:return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',solver_metadata=meta)
            model.setAttr('VBasis',np.zeros(n,dtype=np.int32));model.setAttr('CBasis',cb);model.Params.Presolve=0;model.Params.MultiObjPre=0;model.Params.Method=0
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-started));model.optimize()
            if model.Status!=GRB.OPTIMAL:raise ValueError('Native lexicographic Bellman solve did not reach optimality: '+str(model.Status))
            x=np.array(model.getAttr('X'),dtype='<f8');meta.update(raw_status=model.Status,native_runtime=model.Runtime)
            if abs(x[1]-float(root))>1e-7:raise ValueError('Native value differs from exact observed-state value')
            vars=dict(encoding='observed_day_inventory_mask_binary64',state_values=base64.b64encode(zlib.compress(x.tobytes())).decode(),
                last_day_policy=base64.b64encode(zlib.compress(policy.tobytes())).decode(),exact_initial_value=str(root))
            return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=float(x[1]),variables=vars,solver_metadata=meta,runtime_seconds=model.Runtime,mip_gap=None,error=None)


def run(instance,output,time_limit,only=False):
    raw=instance.read_bytes();data=json.loads(raw)
    if data.get("metadata",{}).get("layout")=="final_departure_calendar":
        result=solve_calendar(data,raw,time_limit,only);output.write_bytes(encode(result));return
    start=time.perf_counter()
    data=json.loads(instance.read_bytes(),object_pairs_hook=core.unique_keys)
    name=data["metadata"]["instance_id"]
    input_sha=hashlib.sha256(instance.read_bytes()).hexdigest()
    states,actions,root,gamma=construct(data)
    from physical import compile_physical
    catalog, _, _ = compile_physical(data)
    supplied = [[tuple(tuple(q) for q in movement) for movement in daily] for daily in data["plans"]]
    if any(set(day) != set(actual) for day,actual in zip(catalog,supplied)):
        raise ValueError("The daily catalog omits or adds a physically possible dispatch plan")

    model=gp.Model("DFRP_discounted_routing")
    model.ModelSense=GRB.MINIMIZE
    model.Params.Threads=1;model.Params.TimeLimit=time_limit
    model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
    v=[model.addVar(lb=-GRB.INFINITY,name=f"V_{s}") for s in range(len(states))]
    model.setObjectiveN(v[root],0,priority=2,abstol=0.0,reltol=0.0,name="observed_initial_state")
    model.setObjectiveN(gp.quicksum(v),1,priority=1,abstol=0.0,reltol=0.0,name="all_states")
    rows=[]
    for s,opts in enumerate(actions):
        for plan,reward,trans in opts:
            den=lcm(reward.denominator,*[(gamma*p).denominator for p in trans.values()])
            a={s:den}
            for j,p in trans.items():a[j]=a.get(j,0)-int(den*gamma*p)
            rhs=int(den*reward)
            if any(abs(x)>2**53 for x in (*a.values(),rhs)):raise ValueError("Inexact binary64 row")
            row=model.addConstr(gp.LinExpr(list(a.values()),[v[j] for j in a])>=rhs,name=f"B_{s}_{plan}")
            rows.append((row,a,rhs))
    model.update()
    for oi,prio in ((0,2),(1,1)):
        model.Params.ObjNumber=oi
        if (model.ObjNPriority!=prio or model.ObjNAbsTol!=0 or model.ObjNRelTol!=0 or model.ObjNWeight!=1
             or any(z.ObjN!=int(oi==1 or i==root) for i,z in enumerate(v))):
            raise ArithmeticError("Native objective does not match the fixed S0 and all-state objectives")
    model.Params.ObjNumber=0
    matrix=[]
    for row,coeff,rhs in rows:
        line=model.getRow(row)
        got={line.getVar(i).index:line.getCoeff(i) for i in range(line.size())}
        if got!=coeff or row.Sense!=">" or row.RHS!=rhs:raise ArithmeticError("Native Bellman row differs")
        matrix.append((row.ConstrName,sorted(coeff.items()),rhs))
    output.parent.mkdir(parents=True,exist_ok=True)
    lp=output.with_suffix(".lp")
    model.write(str(lp))
    m=dict(method="Gurobi discounted Bellman LP with exact rational optimal-policy certificate",
           scope="finite service plans with an exact, complete action catalog and stated calendar conventions",gurobi_version=list(gp.gurobi.version()),
           instance_sha256=input_sha,integer_matrix_sha256=hashlib.sha256(encode(matrix)).hexdigest(),
           lp_sha256=hashlib.sha256(lp.read_bytes()).hexdigest(),rows=model.NumConstrs,columns=model.NumVars,
           all_rows_checked=True,both_objectives_checked=True,root_index=root)
    status="VALIDATED";obj=None;variables={}
    if not only:
        model.optimize()
        status=next((k for k in ("OPTIMAL","INFEASIBLE","INF_OR_UNBD","UNBOUNDED","TIME_LIMIT","INTERRUPTED","NUMERIC",
            "SUBOPTIMAL","SOLUTION_LIMIT") if getattr(GRB,k)==model.Status),f"STATUS_{model.Status}")
        m.update(sol_count=model.SolCount,native_runtime=model.Runtime)
        if model.SolCount:
            obj=float(model.ObjVal)
            policy,vals,gaps=core.optimize(actions,gamma)
            if max(abs(F(z.X)-value) for z,value in zip(v,vals))>F(1,10**8) or abs(F(obj)-vals[root])>F(1,10**8):
                raise ArithmeticError("Native and exact rational solutions differ")
            out=[]
            for s,(day,inv) in enumerate(states):
                out.append(dict(day=day,inventory=inv,native_value=v[s].X,exact_value=str(vals[s]),chosen_plan=actions[s][policy[s]][0],
                    options=[dict(plan=k,reward=str(r),successors=[[j,str(prob)] for j,prob in sorted(tr.items())],
                                  slack=str(gap)) for (k,r,tr),gap in zip(actions[s],gaps[s])]))
            variables=dict(observed_initial_index=root,exact_initial_value=str(vals[root]),state_values_and_policy=out)
    m.update(raw_status=model.Status,optimization_calls=0 if only else 1)
    model.dispose()
    output.write_bytes(encode(dict(instance_id=name,status=status,objective_value=obj,variables=variables,
          runtime_seconds=time.perf_counter()-start,mip_gap=None,solver_metadata=m,error=None)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--instance",type=Path,required=True);p.add_argument("--output",type=Path,required=True)
    p.add_argument("--time-limit",type=float,required=True);p.add_argument("--validate-only",action="store_true")
    a=p.parse_args()
    if not 0 < a.time_limit <= 3600:
        raise ValueError('Expected a positive time limit of at most 3600 seconds')
    run(a.instance, a.output, a.time_limit, a.validate_only)
