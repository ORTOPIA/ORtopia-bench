"""Original full-horizon commitment model with a finer, nonlinear heat-rate calibration per thermal unit."""
import copy
import math
import time
import numpy as np
from scipy import sparse


def refine(data,steps):
    d=copy.deepcopy(data);old=d['sets']['I'];new=[];anchors=[];intermediate=0
    for k,label in enumerate(old[:-1]):
        anchors.append(len(new));new.append(label)
        for j in range(1,steps):
            intermediate+=1;new.append(f'heat{intermediate:04d}')
    anchors.append(len(new));new.append(old[-1]);d['sets']['I']=new
    th=d['thermal'];powers=[];costs=[];drops=[]
    for p,c in zip(th['vertex_output'],th['vertex_cost']):
        power=[];cost=[];drop=[]
        for k in range(len(p)-1):
            # Strictly curved interpolation across each measured heat-rate interval;
            # the endpoint measurements and the original finite piecewise model both remain accessible.
            delta=max(1e-6,1.e-4*abs(c[k+1]-c[k]));drop.append(delta)
            for j in range(steps):
                f=j/steps;power.append((1-f)*p[k]+f*p[k+1]);cost.append((1-f)*c[k]+f*c[k+1]-4*delta*f*(1-f))
        power.append(p[-1]);cost.append(c[-1]);powers.append(power);costs.append(cost);drops.append(max(drop))
    th['vertex_output']=powers;th['vertex_cost']=costs
    d['heat_rate_refinement']={'encoding':'curved_measurement_grid_v1','source_anchor_indices':anchors,'subintervals_per_source_interval':steps}
    return d,drops


def coefficients(d,core):
    sets,H,dt=core.validate(d)
    a=d['heat_rate_refinement']['source_anchor_indices'];old=copy.deepcopy(d);old['sets']['I']=[d['sets']['I'][k] for k in a]
    for k in ['vertex_output','vertex_cost']:old['thermal'][k]=[[row[j] for j in a] for row in d['thermal'][k]]
    rs,_,_=core.validate(old);base,_=core.build(old,rs,H,dt);base.update()
    G=sets['G'];I=sets['I'];other=[k for k in range(len(I)) if k not in set(a)]
    idx=np.arange(len(G)*len(other)*H);g=idx//(len(other)*H);v=(idx//H)%len(other);t=idx%H
    rows={c.ConstrName:i for i,c in enumerate(base.getConstrs())}
    p=np.array([[rows[f'thermal_interpolation[{i},{j}]'] for j in range(1,H+1)] for i in range(len(G))])
    z=np.array([[rows[f'interpolation_normalization[{i},{j}]'] for j in range(1,H+1)] for i in range(len(G))])
    o=np.array(d['thermal']['vertex_output'])[:,other];price=dt*np.array(d['thermal']['vertex_cost'])[:,other]
    mat=sparse.coo_matrix((np.r_[-o[g,v],np.ones(len(idx))],(np.r_[p[g,t],z[g,t]],np.tile(idx,2))),shape=(base.NumConstrs,len(idx))).tocsr()
    return base,sparse.hstack([base.getA(),mat],format='csr'),np.r_[base.getAttr('Obj'),price[g,v]],G,[I[j] for j in other],H


def point_audit(base,mat,price,x):
    if not np.isfinite(x).all():raise ValueError('Nonfinite thermal or network decisions')
    k=base.NumVars
    bounds=max(np.max(np.array(base.getAttr('LB'))-x[:k],initial=0),np.max(x[:k]-np.array(base.getAttr('UB')),initial=0),-np.min(x[k:],initial=0))
    mask=np.array(base.getAttr('VType'))!='C';integral=np.max(abs(x[:k][mask]-np.rint(x[:k][mask])),initial=0)
    residual=mat@x-np.array(base.getAttr('RHS'));sense=np.array(base.getAttr('Sense'))
    row=max(np.max(abs(residual[sense=='=']),initial=0),np.max(residual[sense=='<'],initial=0),np.max(-residual[sense=='>'],initial=0))
    return dict(passed=bool(max(bounds,integral,row)<=1e-5),maximum_bound_residual=float(bounds),maximum_integrality_residual=float(integral),maximum_source_row_residual=float(row),objective_recomputed=float(price@x+base.ObjCon))


def solve_refinement(data,coarse_result,drop_bound,core,limit):
    import gurobipy as gp
    start=time.monotonic()
    base,mat,price,G,I,H=coefficients(data,core);k=base.NumVars;extra=mat.shape[1]-k
    names=base.getAttr('VarName');assert names==coarse_result['variable_names']
    warm=np.r_[coarse_result['values'],np.zeros(extra)];initial=point_audit(base,mat,price,warm)
    if not initial['passed']:raise ValueError(initial)
    dt=data['horizon']['delta_t'];lower=coarse_result['bound']-dt*H*sum(drop_bound)
    with gp.Model('full_calibrated_thermal_heat_rate') as m:
        m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1.e-4
        x=m.addMVar(mat.shape[1],lb=np.r_[base.getAttr('LB'),np.zeros(extra)],ub=np.r_[base.getAttr('UB'),np.full(extra,gp.GRB.INFINITY)],vtype=np.r_[np.asarray(base.getAttr('VType')),np.full(extra,'C')])
        m.setObjective(price@x+base.ObjCon,gp.GRB.MINIMIZE)
        m.addMConstr(mat,x,np.array(base.getAttr('Sense')),np.array(base.getAttr('RHS')))
        x.Start=warm;m.Params.TimeLimit=max(.01,limit-(time.monotonic()-start)-min(25,limit*.025))
        if math.isfinite(lower):m.Params.BestObjStop=lower+abs(lower)*1e-4
        m.optimize()
        if not m.SolCount:raise RuntimeError('Fine thermal dispatch model returned no primal solution')
        actual=x.X;check=point_audit(base,mat,price,actual)
        if not check['passed'] or abs(check['objective_recomputed']-m.ObjVal)>1e-5+1.e-10*abs(m.ObjVal):raise ValueError(check)
        independent=lower
        if m.Status==gp.GRB.OPTIMAL and math.isfinite(m.ObjBound):independent=max(lower,m.ObjBound)
        native=float(m.ObjBound) if math.isfinite(m.ObjBound) and abs(m.ObjBound)<1.e90 else None
        names.extend(f'w[{g},{v},{t}]' for g in G for v in I for t in range(1,H+1))
        ret=dict(status='optimal' if m.ObjVal-independent<=1e-6 else 'feasible_not_proven_optimal',
            objective=float(m.ObjVal),objective_value=float(m.ObjVal),bound=float(independent),solver_bound=native,
            certified_relative_gap=max(0,m.ObjVal-independent)/max(1,abs(m.ObjVal)),
            lifted_warm_value=float(initial['objective_recomputed']),
            lifted_warm_gap_against_fine_lower_bound=max(0,initial['objective_recomputed']-lower)/max(1,abs(lower)),
            native_status=int(m.Status),native_seconds=float(m.Runtime),validation=check,variable_names=names,values=actual.tolist(),
            solver_metadata={'actual_counts':{'variables':int(m.NumVars),'constraints':int(m.NumConstrs)},'native_coarse_bound':float(coarse_result['bound']),'worst_hourly_heat_rate_improvement':sum(drop_bound)})
    base.dispose()
    return ret


def check_submission(data,candidate,core,ctx=None):
    try:
        base,mat,price,G,I,H=coefficients(data,core)
        names=base.getAttr('VarName');names.extend(f'w[{g},{v},{t}]' for g in G for v in I for t in range(1,H+1))
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
        if key in candidate:
            raw=candidate[key]
        else:
            supplied=candidate['variable_names'];vals=candidate['values']
            if len(supplied)!=len(vals) or len(supplied)!=len(names):raise ValueError('Incorrect number of supplied coordinates')
            raw=vals if supplied==names else dict(zip(supplied,vals,strict=True))
        if ctx and (ctx.get('name_map',{}).get('variables') or (isinstance(raw,dict) and any(k not in raw for k in names[:5]))):
            from field_alignment import align_variable_values
            raw=align_variable_values(ctx,names,raw,key)
        if len(raw)!=len(names):raise ValueError('Incorrect number of original decisions')
        actual=np.fromiter((raw[k] for k in names),dtype=float,count=len(names)) if isinstance(raw,dict) else np.asarray(raw,dtype=float)
        if actual.shape!=(len(names),):raise ValueError('A scalar value is required per original decision')
        report=point_audit(base,mat,price,actual)
        for field in ('objective','objective_value'):
            if field in candidate:
                z=float(candidate[field])
                if not math.isfinite(z) or abs(z-report['objective_recomputed'])>1e-5+1e-9*abs(z):raise ValueError('Submitted objective disagrees with thermal and shedding costs')
        if ctx and ctx.get('export_values'):ctx['exported_values']=dict(zip(names,actual.tolist()))
        base.dispose()
        return report
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
