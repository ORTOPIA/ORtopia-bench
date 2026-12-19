from pathlib import Path
import json, sys, math, copy, importlib.util
HERE=Path(__file__).resolve().parent
SOLVER=HERE.parent/'solver_code'

def check(pid,instance,solution,scratch):
    data=json.loads(instance.read_bytes())
    submitted=json.loads(solution.read_bytes())
    if submitted.get('schema_version')=='benchmark.template.v1':
        if not {'instance_sha256','problem_id','decisions'}<=submitted.keys():
            raise ValueError('Missing identity fields')
        submitted=submitted['decisions']
    submitted=dict(submitted)
    case=(data.get('metadata') or {}).get('instance_id',data.get('instance_id',data.get('case',data.get('id'))))
    if case is not None:
        submitted.setdefault('instance_id',case)
    if submitted.get("instance_id")!=case:
        return dict(passed=False,reason="Wrong case identifier")
    if "objective_value" in submitted:
        submitted.setdefault("objective",submitted["objective_value"])
    submitted.pop('instance_sha256',None)
    import check_33 as checker
    if "dispatch" in submitted:
        if "variables" in submitted:
            raise ValueError("Conflicting dispatch representations")
        T,n,L,R,loc,initial,costs,loads,slopes=checker.validate(data)
        def exact(o,keys):
            if type(o)!=dict or set(o)!=set(keys):
                raise ValueError("Missing or extraneous dispatch coordinates")
            return o
        state=exact(submitted["state"],map(str,range(1,T+2)))
        if state["1"]!=initial:
            raise ValueError("Initial state mismatch")
        for row in state.values():
            checker.tensor(row,[n],"state",checker.finite)
        dispatch=exact(submitted["dispatch"],map(str,range(1,T+1)))
        uses=exact(submitted["continuation_segment_usage"],dispatch)
        stages=[]
        for t in range(T):
            key=str(t+1)
            arcs=exact(dispatch[key],loc)
            used=exact(uses[key],loc)
            for i in loc:
                exact(arcs[i],loc)
                for j in loc:
                    exact(arcs[i][j],map(str,range(L+1)))
                if (not isinstance(used[i],list) or any(type(q)!=int or not 1<=q<=R for q in used[i])
                        or len(set(used[i]))!=len(used[i])):
                    raise ValueError("Invalid segment selection")
            x=[[[arcs[i][j][str(l)] for l in range(L+1)] for j in loc] for i in loc]
            checker.tensor(x,[n,n,L+1],"dispatch",checker.finite)
            z=[[int(q in used[j]) for q in range(1,R+1)] for j in loc]
            dc=math.fsum(costs[t][i][j][l]*x[i][j][l] for i in range(n) for j in range(n) for l in range(L+1))
            cc=math.fsum(slopes[t][j][q]*z[j][q] for j in range(n) for q in range(R))
            stages.append(dict(period=t+1,x=x,z=z,r_next=state[str(t+2)],dispatch_cost=dc,
                          continuation_cost=cc,stage_objective=dc+cc))
        submitted["variables"]=dict(locations=loc,initial_state=initial,stages=stages)

    submitted['status']='SUBMITTED'
    submitted['error']=None

    report=checker.check(data,submitted,source_path=SOLVER/'solver.py')
    return report
