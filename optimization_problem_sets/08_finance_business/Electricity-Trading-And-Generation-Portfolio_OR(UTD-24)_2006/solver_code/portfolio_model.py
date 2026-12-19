def financial(gp, c, budget, env, injection, relax):

    GRB = gp.GRB

    m = gp.Model('integrated_trading_generation_1_24', env=env)

    m.Params.Threads = 2

    V = {}

    expected_bounds = []

    T, J, I = c['T'], c['J'], c['sets.I']

    periods = range(1, T + 1)

    peaks = ('on', 'off')

    ep = {'on': 0, 'off': 1}

    A = [(s, t) for s in periods for t in range(s, T + 1)]

    AE = [(s, t, e) for s, t in A for e in peaks]

    TJ = [(t, j) for t in periods for j in range(1, J[t - 1] + 1)]

    TE = [(t, e) for t in periods for e in peaks]

    ITJ = []



    def tri(field, s, t, e=None):

        value = c[field][s - 1][t - s]

        return value if e is None else value[ep[e]]



    def family(name, keys, lb=-GRB.INFINITY, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, bounds=None):

        variables = {}

        for key in keys:

            budget.check()

            upper = tri(bounds, *key) if bounds is not None else ub

            variable = m.addVar(lb=lb, ub=upper, vtype=vtype,

                                name=name + '[' + ','.join(map(str, key)) + ']')

            variables[key] = variable

            if bounds is not None:

                expected_bounds.append((variable, upper, bounds, key))

        V[name] = variables



    for name in ('FP', 'YP'):

        family(name, AE)

    for name in ('FP_plus', 'FP_minus', 'YP_plus', 'YP_minus'):

        family(name, AE, lb=0.0, bounds='bounds.' + name)

    for name in ('FG', 'YG'):

        family(name, A, lb=0.0)

    family('ZP', TE)

    family('ZG', [(t,) for t in periods])

    for name in ('SP', 'TG', 'SG', 'SC', 'SN', 'C'):

        family(name, TJ)

    family('G', ITJ)

    family('U', ITJ, lb=0.0, ub=1.0, vtype=GRB.BINARY)



    def add(expression, name, *index):
        if relax and name in ('period_profit_threshold_10','daily_loss_limit_23'):
            return

        budget.check()

        m.addConstr(expression, name=name + '[' + ','.join(map(str, index)) + ']')



    def previous(component, s, t, e):

        if s == 1:

            field = 'initial.YL' if component == 'YP_plus' else 'initial.YS'

            return c[field][t - 1][ep[e]]

        return V[component][s - 1, t, e]



    for s, t, e in AE:

        k = (s, t, e)

        add(V['FP'][k] == V['FP_plus'][k] - V['FP_minus'][k], 'electricity_trade_decomposition_1', *k)

        add(V['YP'][k] == V['YP_plus'][k] - V['YP_minus'][k], 'electricity_holding_decomposition_2', *k)

        add(V['YP_plus'][k] == previous('YP_plus', s, t, e) + V['FP_plus'][k], 'long_electricity_holding_accumulation_3', *k)

        add(V['YP_minus'][k] == previous('YP_minus', s, t, e) + V['FP_minus'][k], 'short_electricity_holding_accumulation_4', *k)

        gas_previous = c['initial.YG'][t - 1] if s == 1 else V['YG'][s - 1, t]

        # Equation (5) deliberately has one identical equality per peak status.

        add(V['YG'][s, t] == gas_previous + V['FG'][s, t], 'gas_holding_accumulation_5', *k)



    for s in periods:

        for e in peaks:

            for trade, holding, name in (

                ('FP_plus', 'YP_plus', 'long_electricity_liquidity_limit_6'),

                ('FP_minus', 'YP_minus', 'short_electricity_liquidity_limit_7')

            ):

                add(gp.quicksum(V[trade][s, t, e] for t in range(s, T + 1)) <=

                    c['alpha'] * gp.quicksum(previous(holding, s, t, e) for t in range(s, T + 1)), name, s, e)



    for t, e in TE:

        add(V['ZP'][t, e] == (J[t - 1] / 2.0) * gp.quicksum(

            tri('PP', s, t, e) * c['H'][ep[e]] * V['FP'][s, t, e]

            for s in range(1, t + 1)), 'electricity_forward_cost_8', t, e)

    for t in periods:

        add(V['ZG'][t,] == gp.quicksum(tri('PG', s, t) * V['FG'][s, t]

            for s in range(1, t + 1)), 'gas_forward_cost_9', t)



    margin = {}

    for t, j in TJ:

        e = c['mappings.peak_status'][j - 1]

        margin[t, j] = ((c['D'][t - 1][j - 1] * c['P'] -

                         V['SP'][t, j] * c['PS'][t - 1][j - 1]) * c['H'][ep[e]] - V['C'][t, j])

    profits = {}

    for t in periods:

        profits[t] = gp.quicksum(margin[t, j] for j in range(1, J[t - 1] + 1)) - gp.quicksum(V['ZP'][t, e] for e in peaks)

        add(profits[t] >= c['PT'][t - 1], 'period_profit_threshold_10', t)

        add(V['YG'][t, t] == gp.quicksum(V['SG'][t, j] for j in range(1, J[t - 1] + 1)), 'gas_balance_12', t)



    generator_position = {identifier: i + 1 for i, identifier in enumerate(I)}

    fuel_specs = (

        ('Gas', 'SG', 'affine_gas_consumption_13'),

        ('Coal', 'SC', 'affine_coal_consumption_14'),

        ('Nuc', 'SN', 'affine_nuclear_consumption_15')

    )

    for t, j in TJ:

        e = c['mappings.peak_status'][j - 1]

        add(V['YP'][t, t, e] + V['SP'][t, j] + V['TG'][t, j] == c['D'][t - 1][j - 1], 'electricity_balance_11', t, j)

        for fuel_set, variable, name in fuel_specs:

            identifiers = c['sets.' + fuel_set]

            # Intercepts are fixed constants, including when U=0.

            add(V[variable][t, j] == injection[variable][sum(J[:t-1])+j-1], name, t, j)

        add(V['C'][t, j] == V['ZG'][t,] / J[t - 1] + c['NP'][t - 1] * V['SN'][t, j] +

            c['CP'][t - 1] * V['SC'][t, j], 'generation_cost_16', t, j)

        add(V['TG'][t, j] == injection['TG'][sum(J[:t-1])+j-1], 'total_generation_17', t, j)



    for i, t, j in ITJ:

        u, g = V['U'][i, t, j], V['G'][i, t, j]

        old_u = c['initial.U'][i - 1][t - 1] if j == 1 else V['U'][i, t, j - 1]

        add(c['q'][i - 1] * u <= g, 'operating_generation_lower_bound_18', i, t, j)

        add(g <= c['Q'][i - 1] * u, 'operating_generation_upper_bound_18', i, t, j)

        for k in range(j + 1, min(j + c['L'][i - 1] - 1, J[t - 1]) + 1):

            add(u - old_u <= V['U'][i, t, k], 'minimum_up_time_19', i, t, j, k)

        for k in range(j + 1, min(j + c['l'][i - 1] - 1, J[t - 1]) + 1):

            add(old_u - u <= 1 - V['U'][i, t, k], 'minimum_down_time_20', i, t, j, k)

        add(u <= c['W'][i - 1][t - 1][j - 1], 'scheduled_availability_21', i, t, j)

        add(u <= c['varpi'][i - 1][t - 1][j - 1], 'forced_availability_22', i, t, j)



    for day_position, d in enumerate(c['sets.days'], 1):

        t = c['mappings.day_period'][d]

        add(gp.quicksum(margin[t, j] for j in c['mappings.day_segments'][d]) -

            (2.0 / J[t - 1]) * gp.quicksum(V['ZP'][t, e] for e in peaks) + c['ML'] >= 0,

            'daily_loss_limit_23', day_position)

    m.setObjective(gp.quicksum(profits[t] for t in periods), GRB.MAXIMIZE)

    m.update()

    if m.NumVars != c['_N'] - 2*len(I)*sum(J):

        raise RuntimeError('Declared variable count mismatch: built {}, expected {}.'.format(m.NumVars, c['_N']))

    # Fail rather than silently accepting a finite input bound as native infinity.

    for variable, supplied, field, index in expected_bounds:

        if variable.UB != float(supplied):

            raise ValueError('Gurobi did not preserve the finite bound {}{} = {!r}; exact native representation is unavailable.'.format(field, index, supplied))

    budget.check()

    return m, V


"""Optimize each generator's short operating trajectory at the portfolio's physical marginal prices."""
import numpy as np


def unit_dispatch(d):
    units=d['sets']['I'];size=len(units);out=np.zeros((size,sum(d['J'])));on=np.zeros(out.shape,dtype=np.uint8)
    slope=np.array([d['fuel']['b'][i] for i in units]);gas=set(d['sets']['Gas']);coal=set(d['sets']['Coal']);fuels=np.array([0 if i in gas else 1 if i in coal else 2 for i in units]);peak=np.array([int(e=='off') for e in d['mappings']['peak_status']]);low=np.asarray(d['q']);high=np.asarray(d['Q']);initial=np.asarray(d['initial']['U']);up=np.asarray(d['L']);down=np.asarray(d['l']);offset=0
    for t,m in enumerate(d['J']):
        prices=np.array([min(d['PG'][s][t-s] for s in range(t+1)),d['CP'][t],d['NP'][t]])
        margin=np.asarray(d['PS'][t])*np.asarray(d['H'])[peak[:m]]-prices[fuels,None]*slope[:,None]
        generation=np.where(margin>=0,high[:,None],low[:,None]);reward=generation*margin
        available=np.array([np.minimum(w[t],v[t]) for w,v in zip(d['W'],d['varpi'])],dtype=np.uint8)
        best=np.full(size,-np.inf);selected=np.zeros(size,dtype=np.uint8)
        for code in range(1<<m):
            bits=((code>>np.arange(m))&1).astype(np.uint8);valid=np.all(bits<=available,axis=1)
            for j,b in enumerate(bits):
                previous=initial[:,t] if j==0 else bits[j-1]
                differing=np.flatnonzero(bits[j+1:]!=b)
                if len(differing):
                    # Native minimum up/down rules only look forward within this segment sequence.
                    duration=int(differing[0])+1
                    valid&=(previous==b)|((up if b else down)<=duration)
            value=reward@bits;take=valid&(value>best);selected[take]=code;best[take]=value[take]
        if not np.isfinite(best).all():raise ValueError('No physically admissible unit on/off sequence')
        pattern=(selected[:,None]>>np.arange(m))&1
        on[:,offset:offset+m]=pattern;out[:,offset:offset+m]=generation*pattern;offset+=m
    return out,on


def aggregates(d,gen):
    ids=d['sets']['I'];ix={u:j for j,u in enumerate(ids)};aq=d['fuel']['a'];bq=d['fuel']['b'];out={'TG':gen.sum(axis=0)}
    for family,tag in [('Gas','SG'),('Coal','SC'),('Nuc','SN')]:
        chosen=d['sets'][family];positions=[ix[i] for i in chosen];out[tag]=sum(aq[i] for i in chosen)+np.asarray([bq[i] for i in chosen])@gen[positions,:]
    return out


"""Full sparse MILP with the original thermal trajectories and joint physical/forward market balances."""
import time
import numpy as np
from scipy import sparse


def original_keys(key):
    return tuple((0 if i=='on' else 1) if isinstance(i,str) else i-1 for i in key)


def packed_view(controls,output,on,periods):
    class UnitView:
        def __init__(self,values):self.array=values
        def __len__(self):return self.array.size
        def values(self):return map(float,self.array.flat)
        def __getitem__(self,key):
            i,t,j=key
            return float(self.array[i,offset[t]+j])
    offset=np.cumsum([0,*periods])
    witness={k:{original_keys(key):float(value) for key,value in family.items()} for k,family in controls.items() if k not in ('G','U')}
    witness.update(G=UnitView(output),U=UnitView(on))
    return witness


def solve_portfolio(d,core,recipe,limit=3600):
    import gurobipy as gp
    start=time.monotonic()
    budget=core.Budget(start,limit)
    c=core.validate(d,budget)
    gen,on=unit_dispatch(d)
    units,slots=gen.shape
    inject=aggregates(d,gen)
    env=gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    limit_s=lambda:max(.01,budget.remaining())
    financial_model,families=financial(gp,c,budget,env,inject,True)
    financial_model.Params.TimeLimit=limit_s()
    financial_model.optimize()
    if financial_model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Open-risk physical upper bound LP did not converge')
    upper=financial_model.ObjVal
    financial_model.dispose()
    commercial,families=financial(gp,c,budget,env,inject,False)
    commercial.Params.TimeLimit=limit_s()
    commercial.optimize()
    if commercial.Status!=gp.GRB.OPTIMAL:raise ValueError('Economic maximizer did not admit the original risk limits')
    global_values={k:{key:v.X for key,v in a.items()} for k,a in families.items() if k not in ('G','U')}
    # Check all source equations and supplied bounds before passing an incumbent to the full MILP.
    witness=packed_view(global_values,gen,on,d['J'])
    primal=recipe.check_witness(d,witness)
    if not primal['passed']:
        raise ValueError('Original source calculations rejected the economic incumbent: '+str(primal))
    certificates={'upper_bound_relaxing_period_and_day_risk':upper,'feasible_commercial_lp_value':commercial.ObjVal}
    gvars=commercial.getVars()
    grows=commercial.getConstrs()
    global_cols=len(gvars)
    g0=global_cols
    u0=g0+units*slots
    columns=global_cols+2*units*slots
    shape=(units,slots)
    avail=np.array([np.concatenate([np.minimum(a,b) for a,b in zip(w,v)]) for w,v in zip(d['W'],d['varpi'])])
    lower=np.r_[commercial.getAttr('LB',gvars),np.zeros(2*units*slots)]
    upper_bounds=np.r_[commercial.getAttr('UB',gvars),np.repeat(d['Q'],slots),avail.ravel()]
    types=np.r_[np.full(global_cols+gen.size,'C'),np.full(on.size,'B')]
    model=gp.Model('coupled_trading_and_generation',env=env)
    model.Params.Threads=2
    x=model.addMVar(columns,lb=lower,ub=upper_bounds,vtype=types)
    model.setObjective(np.r_[commercial.getAttr('Obj',gvars),np.zeros(2*gen.size)]@x+commercial.ObjCon,gp.GRB.MAXIMIZE)
    # Substitute each physical generator into exactly the same four commercial balance families.
    commercial_rows=commercial.getA().tocoo()
    row=[commercial_rows.row];col=[commercial_rows.col];values=[commercial_rows.data]
    rhs=np.array(commercial.getAttr('RHS',grows))
    lookup={rr.ConstrName:k for k,rr in enumerate(grows)}
    ids=d['sets']['I'];positions={item:i for i,item in enumerate(ids)}
    for fuel,prefix in [('Gas','affine_gas_consumption_13'),('Coal','affine_coal_consumption_14'),('Nuc','affine_nuclear_consumption_15'),(None,'total_generation_17')]:
        use=d['sets'][fuel] if fuel else ids
        ix=np.array([positions[i] for i in use])
        slopes=-np.array([d['fuel']['b'][i] for i in use]) if fuel else -np.ones(len(use))
        intercept=sum(d['fuel']['a'][i] for i in use) if fuel else 0.
        ix_time=0
        for t,m in enumerate(d['J'],1):
            for j in range(1,m+1):
                k=lookup[f'{prefix}[{t},{j}]']
                row.append(np.full(len(use),k,np.int32));col.append(g0+ix*slots+ix_time);values.append(slopes)
                rhs[k]=intercept;ix_time+=1
    matrix=sparse.coo_matrix((np.concatenate(values),(np.concatenate(row),np.concatenate(col))),shape=(len(grows),columns)).tocsr()
    model.addMConstr(matrix,x,np.array(commercial.getAttr('Sense',grows)),rhs)
    del matrix,row,col,values
    # Add thermal equations in matrix batches. Availability is represented by each binary's exact upper bound.
    def block(columns_list,coeffs,rhs):
        count=len(rhs)
        if not count:return
        ix=np.arange(count,dtype=np.int32)
        indices=np.concatenate(columns_list)
        vals=np.concatenate([np.broadcast_to(w,count) for w in coeffs])
        a=sparse.coo_matrix((vals,(np.tile(ix,len(columns_list)),indices)),shape=(count,columns)).tocsr()
        model.addMConstr(a,x,'<',rhs)
    idx=np.arange(units*slots,dtype=np.int32)
    zero=np.zeros(gen.size)
    block([g0+idx,u0+idx],[-1,np.repeat(d['q'],slots)],zero)
    block([g0+idx,u0+idx],[1,-np.repeat(d['Q'],slots)],zero)
    offset=0
    initial=np.asarray(d['initial']['U'])
    for t,m in enumerate(d['J']):
        for j in range(m):
            for k in range(j+1,m):
                for duration,sign in [(d['L'],1),(d['l'],-1)]:
                    use=np.flatnonzero(np.asarray(duration)>k-j)
                    now=u0+use*slots+offset+j
                    cs=[now,now+(k-j)]
                    coeff=[sign,-sign]
                    rhs=np.full(len(use),int(sign<0),dtype=float)
                    if j:cs.append(now-1);coeff.append(-sign)
                    else:rhs+=sign*initial[use,t]
                    block(cs,coeff,rhs)
        offset+=m
    x.start=np.r_[commercial.getAttr('X',gvars),gen.ravel(),on.ravel()]
    model.update()
    assert model.NumVars==c['_N']
    model.Params.TimeLimit=limit_s()
    # The relaxation uses exact per-unit optimal trajectories, cheapest gas delivery contracts
    # and a global optimum over electricity trading once the source risk limits are discarded.
    tolerance=1e-6+1e-10*max(1,abs(upper))
    model.Params.BestObjStop=upper-tolerance
    model.optimize()
    if not model.SolCount:raise RuntimeError('Full original MILP did not retain a feasible solution')
    chosen=x.X
    actual=chosen[:global_cols]
    G=chosen[g0:u0].reshape(shape)
    U=np.rint(chosen[u0:]).astype(np.uint8).reshape(shape)
    controls={k:{key:float(actual[v.index]) for key,v in a.items()} for k,a in families.items() if k not in ('G','U')}
    final=recipe.check_witness(d,packed_view(controls,G,U,d['J']))
    solution_origin='full_native_incumbent'
    if not final['passed']:
        # A very large balance may differ by a few ulps between the matrix
        # solver and the public scalar equations. Keep the preverified
        # commercial/physical incumbent only when it reaches the same bound.
        value=primal['objective_value_including_demand_revenue']
        if upper-value>tolerance or abs(model.ObjVal-value)>tolerance:
            raise RuntimeError('Neither a replayed native solution nor a matching feasible incumbent is available: '+str(final))
        actual=np.array([float(v.X) for v in gvars])
        G,U=gen,on
        final=recipe.check_witness(d,packed_view(global_values,G,U,d['J']))
        if not final['passed']:raise RuntimeError('Certified economic incumbent failed deterministic source replay')
        solution_origin='independently_replayed_matching_commercial_and_unit_incumbent'
    if abs(final['objective_value_including_demand_revenue']-model.ObjVal)>1e-4+1e-8*abs(model.ObjVal):raise RuntimeError('Objective replay disagrees with native result')
    dims={'variables':int(model.NumVars),'constraints':int(model.NumConstrs)}
    proven=(model.Status==gp.GRB.OPTIMAL or model.ObjVal>=upper-tolerance)
    decisions={g.VarName:float(actual[g.index]) for g in gvars}
    for family,array in [('G',G),('U',U)]:
        for i,trajectory in enumerate(array,1):
            offset=0
            for t,m in enumerate(d['J'],1):
                for j in range(1,m+1):
                    decisions[f'{family}[{i},{t},{j}]']=float(trajectory[offset]) if family=='G' else int(trajectory[offset])
                    offset+=1
    result=dict(status='optimal' if proven else 'feasible_not_proven_optimal',objective_value=float(final['objective_value_including_demand_revenue']),solution_origin=solution_origin,
          native_status=int(model.Status),native_seconds=float(model.Runtime),validation=final,certificate=certificates,
          decision_values=decisions,solver_metadata={'actual_counts':dims,'availability_as_variable_bound':True},
          runtime_seconds=time.monotonic()-start)
    model.dispose();commercial.dispose();env.dispose()
    return result

def check_submission(data,candidate,recipe,ctx=None):
    import itertools
    import math
    import numpy as np
    try:
        T=len(data['J'])
        periods=range(1,T+1)
        peaks=['on','off']
        tri=[(s,t) for s in periods for t in range(s,T+1)]
        tj=[(t,j) for t in periods for j in range(1,data['J'][t-1]+1)]
        te=list(itertools.product(periods,peaks))
        tri_e=[(s,t,e) for s,t in tri for e in peaks]
        fields={'FP':tri_e,'YP':tri_e,'FP_plus':tri_e,'FP_minus':tri_e,'YP_plus':tri_e,'YP_minus':tri_e,'FG':tri,'YG':tri,'ZP':te,'ZG':[(t,) for t in periods]}
        fields.update({k:tj for k in ('SP','TG','SG','SC','SN','C')})
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
        coords=candidate[key]
        n=len(data['sets']['I'])
        if ctx and (not isinstance(coords,dict) or ctx.get('name_map',{}).get('variables') or
                    any(k.split('[',1)[0] not in {*fields,'G','U'} for k in itertools.islice(coords,15))):
            from field_alignment import align_variable_values
            names=[f"{name}[{','.join(map(str,k))}]" for name,keys in fields.items() for k in keys]
            names.extend(f'{name}[{i},{t},{j}]' for name in ('G','U') for i in range(1,n+1) for t,j in tj)
            coords=align_variable_values(ctx,names,coords,key)
            if not isinstance(coords,dict):coords=dict(zip(names,coords,strict=True))
        if not isinstance(coords,dict) or len(coords)!=sum(map(len,fields.values()))+2*n*len(tj):raise ValueError('Wrong number of original decisions')
        def read(key):
            value=coords[key]
            if type(value) not in (int,float) or not math.isfinite(value):raise ValueError('Invalid coordinate '+key)
            return float(value)
        gl={family:{k:read(f"{family}[{','.join(map(str,k))}]") for k in keys} for family,keys in fields.items()}
        arrays=[np.fromiter((read(f'{name}[{i},{t},{j}]') for i in range(1,n+1) for t,j in tj),dtype=float,count=n*len(tj)).reshape(n,len(tj)) for name in ('G','U')]
        audit=recipe.check_witness(data,packed_view(gl,*arrays,data['J']))
        objective=audit['objective_value_including_demand_revenue']
        if 'objective_value' in candidate:
            supplied=float(candidate['objective_value'])
            if not math.isfinite(supplied) or abs(supplied-objective)>1e-6+1e-8*abs(objective):raise ValueError('Submitted objective disagrees with source replay')
        if ctx and ctx.get('export_values'):ctx['exported_values']=coords
        return dict(audit,objective_recomputed=objective)
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
