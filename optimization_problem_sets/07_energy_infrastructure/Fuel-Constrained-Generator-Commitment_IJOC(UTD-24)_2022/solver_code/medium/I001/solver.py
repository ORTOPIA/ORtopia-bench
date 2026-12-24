from __future__ import annotations
import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def _to_int(value_in, default_value=0):
    try:
        return int(value_in)
    except (TypeError, ValueError):
        raise ValueError("Required integer value is invalid")

def _to_float(value_in, default_value=0.0):
    try:
        return float(value_in)
    except (TypeError, ValueError):
        raise ValueError("Required numeric value is invalid")

def _safe_dict(value_in):
    return value_in if isinstance(value_in, dict) else {}

def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))

def _safe_var_value(var_obj, default_value=0.0):
    try:
        value = var_obj.X
    except AttributeError:
        value = None
    if value is None:
        raise ValueError("Required numeric value is invalid")
    return float(value)

def _safe_binary_value(var_obj):
    return int(round(_safe_var_value(var_obj, 0.0)))

def _extract_default_parameters(data):
    source_data = _safe_dict(data.get("source_data"))
    base_data = _safe_dict(source_data.get("base_from_paper"))
    shared_params = _safe_dict(base_data.get("shared_generator_parameters"))
    scenario_params = _safe_dict(base_data.get("scenario_parameters"))
    return shared_params, scenario_params

def _build_periods(data, params_data, symbol_data, shared_params):
    periods = _safe_dict(data.get("sets")).get("periods", [])
    if isinstance(periods, list) and periods:
        return [_to_int(p, p) for p in periods]

    horizon = _to_int(
        symbol_data.get("T", params_data.get("T", shared_params.get("T", 0))),
        0,
    )
    if horizon <= 0:
        return []
    return list(range(1, horizon + 1))

def _get_initial_condition(initial_data, key_candidates, default_value):
    if not isinstance(initial_data, dict):
        return default_value
    for key in key_candidates:
        if key in initial_data:
            return initial_data.get(key)
    return default_value

def _extract_period_map(raw_value, periods, default_value=None, required=False, name="parameter"):
    result = {}
    if isinstance(raw_value, dict):
        for period in periods:
            if period in raw_value or str(period) in raw_value:
                result[period] = _to_float(raw_value.get(period, raw_value.get(str(period))), 0.0)
            elif required:
                raise ValueError(f"Missing value for {name}[{period}].")
            else:
                result[period] = _to_float(default_value if default_value is not None else 0.0, 0.0)
        return result

    if isinstance(raw_value, list):
        if len(raw_value) != len(periods):
            raise ValueError(f"{name} must contain exactly {len(periods)} entries.")
        for idx, period in enumerate(periods):
            result[period] = _to_float(raw_value[idx], 0.0)
        return result

    if raw_value is not None:
        scalar = _to_float(raw_value, 0.0)
        return {period: scalar for period in periods}

    if required:
        raise ValueError(f"{name} must be provided.")

    fill = _to_float(default_value if default_value is not None else 0.0, 0.0)
    return {period: fill for period in periods}

def _build_piecewise_costs(model, periods, x, period_length, spec):
    breakpoints_raw = spec.get("breakpoints_by_period", spec.get("breakpoints_MW"))
    values_raw = spec.get("values_by_period", spec.get("values"))
    if not isinstance(breakpoints_raw, dict) or not isinstance(values_raw, dict):
        raise ValueError("Piecewise-linear f_t requires per-period breakpoint and value dictionaries.")

    cost_vars = {}
    for period in periods:
        points = breakpoints_raw.get(period, breakpoints_raw.get(str(period)))
        values = values_raw.get(period, values_raw.get(str(period)))
        if not isinstance(points, list) or not isinstance(values, list) or len(points) != len(values) or len(points) < 2:
            raise ValueError(f"f_t piecewise data for period {period} is invalid.")
        x_points = [_to_float(value, 0.0) for value in points]
        y_points = [period_length * _to_float(value, 0.0) for value in values]
        cost_vars[period] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_cost_{period}")
        model.addGenConstrPWL(x[period], cost_vars[period], x_points, y_points, name=f"f_t_{period}")
    return cost_vars

def _build_generation_cost(periods, model, x, params_data, symbol_data, period_length):
    f_spec = params_data['f_t']
    if not isinstance(f_spec, dict): raise ValueError('f_t must provide exact PWL pairs')
    return _build_piecewise_costs(model, periods, x, period_length, f_spec)

def _load_input():
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("SOLVER_INPUT_JSON", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON provided.")
    return json.loads(payload)

def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

def commitment_data(data):
    import numpy as np
    t=data['sets']['periods'];n=len(t);p=data['parameters'];init=data['initial_conditions']
    if t != list(range(1,n+1)) or p['minimum_up_time_L']!=2 or p['minimum_down_time_ell']!=2:
        raise ValueError('Expected consecutive periods and the calibrated two-period minimum times')
    spec=p['f_t'];bp=np.asarray(spec['breakpoints_MW']['1'],dtype=float)
    if len(bp)<2 or np.any(np.diff(bp)<=0) or bp[0]!=0 or bp[-1]<p['C_upper']:
        raise ValueError('Invalid generation-cost breakpoints')
    for pts in spec['breakpoints_MW'].values():
        if pts!=spec['breakpoints_MW']['1']:raise ValueError('The shared-grid storage layout requires identical breakpoints')
    keys=list(map(str,t));cost=np.asarray([spec['values'][k] for k in keys])*float(data['period_length'])
    idle=np.array([p['c_t'][k] for k in keys]);revenue=np.array([p['xi_t'][k] for k in keys])
    if cost.shape!=(n,len(bp)) or not all(np.isfinite(v).all() for v in (idle,revenue,bp,cost)):raise ValueError('Nonfinite or missing generation-cost data')
    return n,p,init,bp,cost,idle,revenue
def interpolate_cost(bp,cost,output):
    import numpy as np
    idx=np.clip(np.searchsorted(bp,output,side='right')-1,0,len(bp)-2)
    t=np.arange(len(output));fraction=(output-bp[idx])/(bp[idx+1]-bp[idx])
    return cost[t,idx]+fraction*(cost[t,idx+1]-cost[t,idx])
def check_commitment(data,candidate,tolerance=1e-5):
    import numpy as np
    n,p,init,bp,cost,idle,revenue=commitment_data(data);v=candidate['decision_values']
    if len(v)!=4*n:raise ValueError('Expected every commitment, startup, dispatch and cost decision')
    y,u,x,f=(np.fromiter((v[f'{k}_{j}'] for j in range(1,n+1)),dtype=float,count=n) for k in ('y','u','x','f_cost'))
    if not all(np.isfinite(a).all() for a in (y,u,x,f)):raise ValueError('Nonfinite power decision')
    y0=init['initial_on'];x0=init['initial_generation'];py=np.r_[y0,y[:-1]];px=np.r_[x0,x[:-1]];u2=u+np.r_[0,u[:-1]]
    y2=np.r_[y0,y0,y[:-2]][:n];r=p['V_ramp'];v0=p['V_startup_shutdown']
    residuals={}
    for name,arr in [('binary_on',np.minimum(abs(y),abs(y-1))),('binary_start',np.minimum(abs(u),abs(u-1))),('nonnegative',max(-x.min(),-f.min())),
                     ('1b',u2-y),('1c',u2+y2-1),('1d',y-py-u),('1e',p['C_lower']*y-x),('1f',x-p['C_upper']*y),
                     ('1g',x-px-r*py-v0*(1-py)),('1h',px-x-r*y-v0*(1-y)),('1i',x.sum()-p['fuel_supply_Q']),
                     ('period_cost',abs(f-interpolate_cost(bp,cost,x)))]:
        residuals[name]=max(0.,float(np.max(arr)))
    objective=float(f.sum()+idle@y+p['startup_cost']*u.sum()+p['shutdown_cost']*((py-y+u).sum())-revenue@x)
    claim=candidate.get('objective_value',candidate.get('objective',objective))
    return dict(passed=bool(max(residuals.values())<=tolerance and abs(claim-objective)<=max(tolerance,1e-9*abs(objective))),
                method='fuel_commitment_period_checks',variables=4*n,linear_constraints=7*n+1,general_constraints=n,
                residuals=residuals,objective_recomputed=objective)
def commitment_fuel_bound(p,bp,cost,idle,revenue):
    """Lagrangian lower bound from a common fuel price, retaining all one-period costs."""
    import numpy as np
    if min(p['shutdown_cost'],p['startup_cost'])<0:raise ValueError('Negative transition charge')
    n=len(idle);lo,hi=p['C_lower'],p['C_upper'];Q=p['fuel_supply_Q']
    power=np.r_[lo,bp[(bp>lo)&(bp<hi)],hi]
    output=np.r_[0.,power]
    net=np.empty((n,len(output)))
    net[:,0]=cost[:,0]
    for j,rate in enumerate(power,1):
        net[:,j]=interpolate_cost(bp,cost,np.full(n,rate))+idle-revenue*rate
    def evaluate(price):
        values=net+price*output
        j=np.argmin(values,axis=1)
        return float(values[np.arange(n),j].sum()-price*Q),float(output[j].sum())
    # The minimum of each piecewise-linear period function is attained at an endpoint.
    # All other time couplings are relaxed. Any nonnegative price therefore gives a valid bound.
    a=0.;b=max(1.,float(np.max((net[:,[0]]-net[:,1:])/power)))+1.
    bound,dispatch=evaluate(a);best_price=a
    if dispatch>Q:
        for _ in range(40):
            m=(a+b)/2;value,dispatch=evaluate(m)
            if value>bound:bound,best_price=value,m
            if dispatch>Q:a=m
            else:b=m
    # Account for floating-point reduction errors and keep the bound conservative.
    slack=2e-12*np.abs(net).max(axis=1).sum()+2.e-12*(abs(bound)+best_price*Q+1)
    return dict(lower_bound=float(bound-slack),fuel_price=best_price,roundoff_allowance=float(slack),method='relax interperiod, commitment transition and ramp constraints; dualize the single shared fuel limit')


def solve_commitment(data):
    import time
    started=time.monotonic()
    import os
    deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    n,p,init,bp,cost,idle,revenue=commitment_data(data)
    I=sparse.eye(n,format='csc');P=sparse.eye(n,k=-1,format='csc');P2=sparse.eye(n,k=-2,format='csc')
    zero=sparse.csc_matrix((n,n));r=p['V_ramp'];v0=p['V_startup_shutdown'];y0=init['initial_on'];x0=init['initial_generation']
    blocks=[[-I,I+P,None,zero],[P2,I+P,None,None],[I-P,-I,None,None],[p['C_lower']*I,None,-I,None],[-p['C_upper']*I,None,I,None],
            [-(r-v0)*P,None,I-P,None],[-(r-v0)*I,None,P-I,None]]
    matrix=sparse.bmat(blocks,format='csc')
    total=sparse.csr_matrix((np.ones(n),(np.zeros(n,dtype=int),np.arange(2*n,3*n))),shape=(1,4*n))
    matrix=sparse.vstack([matrix,total],format='csc');matrix.eliminate_zeros()
    rhs=np.concatenate([np.full(n,k,dtype=float) for k in (0,1,0,0,0,v0,v0)])
    rhs[n:n+2]-=y0;rhs[2*n]+=y0;rhs[5*n]+=x0+(r-v0)*y0;rhs[6*n]-=x0;rhs=np.append(rhs,p['fuel_supply_Q'])
    obj=np.r_[idle,np.full(n,p['startup_cost']+p['shutdown_cost']),-revenue,np.ones(n)];obj[n-1]-=p['shutdown_cost']
    lower=commitment_fuel_bound(p,bp,cost,idle,revenue)
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.setParam('TimeLimit',3600)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=4*n,numconstrs=7*n+1,obj=obj,objcon=p['shutdown_cost']*y0,vtype=np.r_[np.full(2*n,b'B'),np.full(2*n,b'C')],rhs=rhs,sense=np.full(7*n+1,b'<'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,blocks
            variables=model.getVars();points=bp.tolist()
            for j,curve in enumerate(cost):
                model.addGenConstrPWL(variables[2*n+j],variables[3*n+j],points,curve.tolist())
            model.update()
            start=None
            avg=np.nextafter(min(p['fuel_supply_Q']/n,p['C_upper']),0.)
            if y0==1 and p['C_lower']<=avg<=p['C_upper'] and abs(avg-x0)<=r:
                x=np.full(n,avg);f=interpolate_cost(bp,cost,x)
                # A fuel-neutral reallocation toward higher net revenue improves
                # the original feasible dispatch before handing the full MILP to Gurobi.
                seg=int(np.clip(np.searchsorted(bp,avg,side='right')-1,0,len(bp)-2))
                slope=(cost[:,seg+1]-cost[:,seg])/(bp[seg+1]-bp[seg])
                change=revenue-slope;change[0]=0.;change[1:]-=np.mean(change[1:])
                room=[1.]
                if np.any(change>0):room.append((p['C_upper']-avg)/np.max(change))
                if np.any(change<0):room.append((avg-p['C_lower'])/-np.min(change))
                swing=float(np.max(np.abs(np.diff(change)),initial=0))
                if swing:room.append(r/swing)
                step=max(0.,min(room))*(1-1e-12);score=float(f.sum()-revenue@x)
                for fraction in (.25,.5,.75,1.):
                    trial=avg+fraction*step*change
                    trial_cost=interpolate_cost(bp,cost,trial)
                    value=float(trial_cost.sum()-revenue@trial)
                    if value<score:score,x,f=value,trial,trial_cost
                start=np.stack([np.ones(n),np.zeros(n),x,f])
                model.setAttr('Start',variables,start.ravel())
                del x,f
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-35)
            model.optimize()
            native=bool(model.SolCount)
            if not native and start is None:raise RuntimeError(f'Gurobi returned {model.Status} without a feasible commitment')
            values=np.asarray(model.getAttr('X')).reshape(4,n) if native else start
            objective=model.ObjVal if native else float(obj@start.ravel()+p['shutdown_cost']*y0)
            named={f'{key}_{j}':float(v) for key,group in zip(('y','u','x','f_cost'),values) for j,v in enumerate(group,1)}
            result=dict(status='optimal' if model.Status==gp.GRB.OPTIMAL else 'feasible_not_proven_optimal',decision_values=named,objective_value=objective,
                        solver_metadata=dict(returned_native_incumbent=native,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs),rows=model.NumConstrs,general_constraints=model.NumGenConstrs,nonzeros_in_linear_rows=model.NumNZs,raw_status=model.Status,runtime_seconds=model.Runtime,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started))
            if not native:result['source_of_feasible_schedule']='fuel-neutral improvement of the all-on feasible schedule'
            result['independent_bound']=lower;result['best_bound']=lower['lower_bound']
            if abs(model.ObjBound)<gp.GRB.INFINITY:result['best_bound']=max(result['best_bound'],model.ObjBound)
            result['mip_gap']=abs(objective-result['best_bound'])/max(1e-12,abs(objective))
            result['validation']=check_commitment(data,result);return result


def solve(data):
    if data.get("matrix_layout")=="long_commitment":
        return solve_commitment(data)
    start_time = time_module.time()

    try:
        if not isinstance(data, dict):
            raise ValueError("Input data must be a dictionary.")

        params_data = data['parameters']
        required=['minimum_up_time_L','minimum_down_time_ell','C_lower','C_upper','V_ramp','V_startup_shutdown','fuel_supply_Q','c_t','xi_t','startup_cost','shutdown_cost','f_t']
        missing=[k for k in required if k not in params_data]
        if missing: raise ValueError('Missing required parameters: '+', '.join(missing))
        initial_source=dict(data.get('initial_conditions',{}))
        for key,aliases in {'y_0':['initial_on','initial_commitment','unit_on_at_t0'],'x_0':['initial_generation','generation_at_t0']}.items():
            if key not in initial_source:
                matches=[initial_source[a] for a in aliases if a in initial_source]
                if not matches: raise ValueError('Missing initial_conditions.'+key)
                if any(v!=matches[0] for v in matches): raise ValueError('Conflicting initial-condition aliases')
                initial_source[key]=matches[0]
        if 'period_length' not in data: raise ValueError('Missing period_length')
        symbol_data = _safe_dict(data.get("model_parameters_matching_original_symbols"))
        initial_data = initial_source
        shared_params, scenario_params = _extract_default_parameters(data)

        periods = _build_periods(data, params_data, symbol_data, shared_params)
        if not periods or periods != list(range(1,len(periods)+1)):
            raise ValueError('Periods must be exactly 1,...,T in order')

        l_up=int(params_data['minimum_up_time_L'])
        l_down=int(params_data['minimum_down_time_ell'])
        if l_up<1 or l_down<1 or l_up!=params_data['minimum_up_time_L'] or l_down!=params_data['minimum_down_time_ell']:
            raise ValueError('L and ell must be positive integer durations')
        c_lower = _to_float(
            symbol_data.get("C_lower", params_data.get("C_lower", shared_params.get("C_lower", 0.0))),
            0.0,
        )
        c_upper = _to_float(
            symbol_data.get("C_upper", params_data.get("C_upper", shared_params.get("C_upper", 0.0))),
            0.0,
        )
        ramp_limit = _to_float(
            symbol_data.get("V", params_data.get("V_ramp", shared_params.get("V_ramp", 0.0))),
            0.0,
        )
        startup_shutdown_ramp = _to_float(
            symbol_data.get(
                "V_bar",
                params_data.get(
                    "V_startup_shutdown",
                    shared_params.get("V_startup_shutdown", ramp_limit),
                ),
            ),
            ramp_limit,
        )
        fuel_supply = _to_float(
            symbol_data.get("Q", params_data.get("fuel_supply_Q", scenario_params.get("Q", 0.0))),
            0.0,
        )

        c_t = _extract_period_map(
            symbol_data.get("c_t", params_data.get("c_t", params_data.get("fixed_online_cost"))),
            periods,
            default_value=0.0,
            required=True, name="c_t",
        )
        xi_t = _extract_period_map(
            symbol_data.get("xi_t", params_data.get("xi_t", params_data.get("electricity_price_by_period"))),
            periods,
            default_value=0.0,
            required=True, name="xi_t",
        )
        startup_cost = _to_float(
            symbol_data.get("U_bar", params_data.get("U_bar", params_data.get("startup_cost", 0.0))),
            0.0,
        )
        shutdown_cost = _to_float(
            symbol_data.get("U_under", params_data.get("U_under", params_data.get("shutdown_cost", 0.0))),
            0.0,
        )

        initial_on=float(initial_data['y_0'])
        initial_generation=float(initial_data['x_0'])
        period_length=float(data['period_length'])
        import os, time
        deadline=min(time.monotonic()+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        time_limit_seconds=3600

        model = gp.Model("fuel_constrained_unit_commitment")
        model.Params.LogToConsole=0
        model.Params.Threads=1
        model.Params.MIPGap=0.
        model.Params.MIPGapAbs=0.
        model.Params.NodefileStart=.25
        if os.environ.get('BENCHMARK_SOLVER_LOG'):
            model.Params.LogFile=os.environ['BENCHMARK_SOLVER_LOG']
        model.Params.TimeLimit = float(time_limit_seconds)

        y = {t: model.addVar(vtype=GRB.BINARY, name=f"y_{t}") for t in periods}
        u = {t: model.addVar(vtype=GRB.BINARY, name=f"u_{t}") for t in periods}
        x = {t: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_{t}") for t in periods}
        generation_cost = _build_generation_cost(periods, model, x, params_data, symbol_data, period_length)

        objective = gp.quicksum(
            generation_cost[t]
            + c_t[t] * y[t]
            + startup_cost * u[t]
            + shutdown_cost * ((initial_on if idx == 0 else y[periods[idx - 1]]) - y[t] + u[t])
            - xi_t[t] * x[t]
            for idx, t in enumerate(periods)
        )
        model.setObjective(objective, GRB.MINIMIZE)

        for idx, t in enumerate(periods):
            prev_y = initial_on if idx == 0 else y[periods[idx - 1]]
            prev_x = initial_generation if idx == 0 else x[periods[idx - 1]]

            model.addConstr(y[t] - prev_y - u[t] <= 0.0, name=f"1d_{t}")
            model.addConstr(x[t] >= c_lower * y[t], name=f"1e_{t}")
            model.addConstr(x[t] <= c_upper * y[t], name=f"1f_{t}")
            model.addConstr(
                x[t] - prev_x <= ramp_limit * prev_y + startup_shutdown_ramp * (1 - prev_y),
                name=f"1g_{t}",
            )
            model.addConstr(
                prev_x - x[t] <= ramp_limit * y[t] + startup_shutdown_ramp * (1 - y[t]),
                name=f"1h_{t}",
            )

        for idx, t in enumerate(periods):
            start_idx = max(0, idx - l_up + 1)
            relevant_periods = periods[start_idx: idx + 1]
            model.addConstr(
                gp.quicksum(u[k] for k in relevant_periods) <= y[t],
                name=f"1b_{t}",
            )

        for idx, t in enumerate(periods):
            reference_idx = idx - l_down
            reference_y = initial_on if reference_idx < 0 else y[periods[reference_idx]]
            relevant_periods = periods[max(0, idx - l_down + 1): idx + 1]
            model.addConstr(
                gp.quicksum(u[k] for k in relevant_periods) <= 1 - reference_y,
                name=f"1c_{t}",
            )

        model.addConstr(
            gp.quicksum(x[t] for t in periods) <= fuel_supply,
            name="1i",
        )

        native_started=time.monotonic()
        model.Params.TimeLimit=max(0.,deadline-native_started)
        checked_optimize(model)
        native_returned=time.monotonic()

        status_text = _status_name(model.Status)
        objective_value = float(model.ObjVal) if model.SolCount > 0 else None

        if model.SolCount == 0:
            return {'status':status_text,'objective_value':None,'variables':{},'solve_time':time_module.time()-start_time}
        generation_by_period = {str(t): _safe_var_value(x[t], 0.0) for t in periods}
        commitment_by_period = {str(t): _safe_binary_value(y[t]) for t in periods}
        startup_by_period = {str(t): _safe_binary_value(u[t]) for t in periods}
        shutdown_by_period = {}
        for idx, t in enumerate(periods):
            prev_on = initial_on if idx == 0 else commitment_by_period[str(periods[idx - 1])]
            shutdown_by_period[str(t)] = int(round(prev_on - commitment_by_period[str(t)] + startup_by_period[str(t)]))

        total_generation = sum(generation_by_period[str(t)] for t in periods)

        result = {
            "status": status_text,
            "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
            "decision_values": {v.VarName:v.X for v in model.getVars()},
            "objective_value": objective_value,
            "best_bound": float(model.ObjBound),
            "mip_gap": float(model.MIPGap),
            "solver_metadata": {
                "raw_status": int(model.Status),
                "runtime_seconds": float(model.Runtime),
                "native_started_monotonic": native_started,
                "native_returned_monotonic": native_returned,
                "native_time_limit_seconds": float(model.Params.TimeLimit),
                "mip_gap_tolerance": float(model.Params.MIPGap),
            },
            "solve_time": round(time_module.time() - start_time, 4),
            "periods": periods,
            "variables": {
                "x_t": generation_by_period,
                "y_t": commitment_by_period,
                "u_t": startup_by_period,
            },
            "derived_variables": {
                "shutdown_indicator": shutdown_by_period,
            },
            "totals": {
                "total_generation": total_generation,
                "total_fuel_used": total_generation,
                "fuel_supply": fuel_supply,
            },
            "model_metadata": {
                "objective_sense": "minimize",
                "problem": data.get("problem", "fuel-constrained unit commitment"),
            },
        }

        if status_text not in {"Optimal", "TimeLimit"}:
            result["error"] = f"Solver finished with status {status_text}"
        return result

    except Exception as exc:
        return {
            "status": "Error",
            "objective_value": None,
            "error": str(exc),
            "solve_time": round(time_module.time() - start_time, 4),
        }

def main():
    try:
        data = _load_input()
        result = solve(data)
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except Exception as exc:
        print(
            json.dumps(
                {
                    "status": "Error",
                    "objective_value": None,
                    "error": str(exc),
                    "solve_time": 0.0,
                },
                ensure_ascii=False,
                indent=2,
            )
        )

if __name__ == "__main__":
    main()
