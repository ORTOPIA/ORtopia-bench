from appointment_blocks import appointment_layout,appointment_params
"""All-attendance appointment permutations and a closed-form witness for the source rows."""
import json
import math


def calendar_states(data, candidate):
    import numpy as np
    p = json.loads(candidate['appointment_policy'])
    n, m, price, duration, wait, length, big_m, overtime = appointment_params(data)
    if data.get('scenario_structure') != 'all_show' or set(p) != {'order', 'appointments'}:
        raise ValueError('Invalid all-attendance calendar')
    order = p['order']
    if type(order)!=list or len(order)!=n or any(type(i)!=int for i in order) or sorted(order)!=list(range(1,n+1)):
        raise ValueError('Patient order must be a permutation')
    if type(p['appointments'])!=list or len(p['appointments'])!=m or any(type(x) not in (float,int) for x in p['appointments']):
        raise ValueError('A calendar needs one time per position and its closing time')
    appointments=np.asarray(p['appointments'],dtype=float)
    objective=candidate['objective']
    if type(objective) not in (float,int) or not math.isfinite(objective) or not np.isfinite(appointments).all():
        raise ValueError('Nonfinite appointment decision')
    idx=np.asarray(order)-1
    service=duration[idx]
    completion=np.zeros(m)
    for i in range(n):
        completion[i+1]=max(appointments[i],completion[i])+service[i]
    idle=np.maximum(0.,appointments-completion)
    overtime_by_label=np.r_[np.maximum(0.,appointments[:-1]+np.cumsum(service[::-1])[::-1]-length),0.]
    cost_by_label=np.cumsum(np.r_[0.,idle[1:]*price[1:]])+overtime*overtime_by_label
    pre=np.r_[0.,np.cumsum(service)[:-1]]
    previous=np.maximum.accumulate(appointments[:-1]-pre)[:-1]
    res={
        'appointment_nonnegative':max(0.,-appointments.min()),
        'first_and_last':max(abs(appointments[0]),abs(appointments[-1]-length)),
        'completion_disjunction':max(0.,np.max(np.abs(appointments[:-1]-completion[:-1]))-big_m),
        'wait_guarantees':max(0.,np.max(previous+pre[1:]-appointments[1:n]-wait[idx[1:]],initial=0.)),
        'end_breakpoint_interval':max(0.,np.sum(idle[:n-1])-length),
        'breakpoint_prices':max(0.,price[-1]*(np.max(duration)-np.min(duration))-big_m),
        'cost_epigraph':max(0.,float(cost_by_label.max())-objective),
    }
    return idx,appointments,completion,idle,overtime_by_label,res,float(cost_by_label.max())


def check_policy(data,candidate,tol=1e-5):
    n=data['n'];m=n+1;tri=n*m//2
    variables=sum(math.prod(shape) for shape in appointment_layout(n).values())
    rows=3*m+2+m*m+7*m*n+3*n+6*m*n*n+m*m*n*n+n**3+n*n+m*tri
    report=dict(variables=variables,constraints=rows,method='full_appointment_MILP_by_shared_all_attendance_calendar')
    try:
        _,_,_,_,_,res,value=calendar_states(data,candidate)
    except (ValueError,TypeError,KeyError) as exc:
        return dict(report,passed=False,error=str(exc))
    return dict(report,passed=max(res.values())<=tol,residuals=res,objective_recomputed=candidate['objective'],minimum_epigraph_for_this_calendar=value)


def solve_policy(data):
    import os
    import time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic()
    deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    n,m,price,duration,_,length,big_m,_=appointment_params(data)
    slack=length-duration.sum()
    if slack<1/big_m or big_m<max(length,price.max()*duration.max()):
        raise ValueError('All-attendance factorization does not apply')
    square=n*n
    columns=square+n
    ptr=np.r_[2*np.arange(square+1,dtype=np.int32),2*square+np.arange(1,n+1,dtype=np.int32)]
    indices=np.empty(2*square+n,dtype=np.int32)
    indices[:2*square:2]=np.repeat(np.arange(n,dtype=np.int32),n)
    indices[1:2*square:2]=n+np.tile(np.arange(n,dtype=np.int32),n)
    indices[2*square:]=2*n
    # The permutation polytope is integral. This is an optimum primal-dual
    # start for the original zero-cost assignment block and least-cost idle block.
    order=np.argsort(duration,kind='stable')
    primal=np.zeros(columns)
    primal[n*np.arange(n)+order]=1
    primal[square+int(np.argmin(price[1:]))]=slack
    dual=np.r_[np.zeros(2*n),price[1:].min()]
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=columns,numconstrs=2*n+1,obj=np.r_[np.zeros(square),price[1:]],
                          ub=np.r_[np.ones(square),np.full(n,gp.GRB.INFINITY)],
                          sense=np.full(2*n+1,b'='),rhs=np.r_[np.ones(2*n),slack],
                          constr_csc=(np.ones(len(indices)),indices,ptr)) as model:
            model.Params.Method=0;model.Params.Presolve=0;model.Params.LPWarmStart=1
            model.Params.TimeLimit=max(.001,deadline-time.monotonic()-1)
            model.setAttr('PStart',primal);model.setAttr('DStart',dual)
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f'Appointment LP did not return optimality: {model.Status}')
            values=np.asarray(model.getAttr('X'))
            grid=values[:square].reshape(n,n)
            order=np.argmax(grid,axis=1)
            if not np.all(grid[np.arange(n),order]>1-1e-7) or len(set(order.tolist()))!=n:
                from scipy.sparse import csr_matrix
                from scipy.sparse.csgraph import maximum_bipartite_matching
                order=maximum_bipartite_matching(csr_matrix(grid>1e-12),perm_type='column')
                if np.min(order)<0:raise ArithmeticError('Fractional assignment support lacks a perfect matching')
            allocation=np.r_[0.,values[square:]]
            objective=float(model.ObjVal)
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                      runtime_seconds=model.Runtime,native_objective=objective,peak_allocated_GB=model.MaxMemUsed,
                      total_solve_limit_seconds=3600,original_patient_position_decisions=square,
                      optimization_method='Original all-attendance idle allocation with an integral patient-position assignment block')
    bound=float(slack*price[1:].min())
    if abs(objective-bound)>1e-5:raise ArithmeticError('Calendar does not attain the original idle-cost lower bound')
    appointments=np.r_[0.,np.cumsum(duration[order])]+np.cumsum(allocation)
    appointments[-1]=length
    outputs={'order':(order+1).tolist(),'appointments':appointments.tolist()}
    solution=dict(status='optimal',objective=objective,best_bound=bound,mip_gap=0.,
                  appointment_policy=json.dumps(outputs,separators=(',',':'),allow_nan=False),solver_metadata=meta)
    solution['validation']=check_policy(data,solution)
    if not solution['validation']['passed']:raise ArithmeticError(solution['validation'])
    return solution


def appointment_cli():
    import argparse
    import random
    from pathlib import Path
    parser=argparse.ArgumentParser()
    parser.add_argument('--size',type=int,default=1000)
    parser.add_argument('--calendar-permutation',action='store_true')
    parser.add_argument('--seed',type=int,required=True)
    parser.add_argument('--scale',choices=['large'],required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    source=_load_component('generator.py','appointment_input')
    data,_,_=source.generate(args.size,random.Random(args.seed))
    data['permutation_calendar_layout']='all-show-permutation-calendar-v1'
    solution=solve_policy(data)
    args.out.mkdir(parents=True,exist_ok=True)
    for name,doc in [('instance',data),('solution',solution)]:
        (args.out/(name+'.json')).write_text(json.dumps(doc,ensure_ascii=False,allow_nan=False,separators=(',',':'))+'\n','utf8')
