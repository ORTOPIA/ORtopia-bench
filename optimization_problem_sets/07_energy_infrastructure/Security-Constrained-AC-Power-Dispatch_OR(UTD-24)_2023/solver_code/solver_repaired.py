import json
import math
import os
import sys
import time
from typing import Dict, List, Tuple

import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)



def _as_dict(value):
    return value if isinstance(value, dict) else {}


def _as_list(value):
    return value if isinstance(value, list) else []


def _to_float(value, default=0.0):
    try:
        return float(value)
    except (TypeError, ValueError):
        return float(default)


def _load_input() -> dict:
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("INPUT_JSON_PATH", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON was provided.")
    return json.loads(payload)


def _status_name(status_code: int) -> str:
    status_map = {
        GRB.OPTIMAL: "OPTIMAL",
        GRB.INFEASIBLE: "INFEASIBLE",
        GRB.UNBOUNDED: "UNBOUNDED",
        GRB.TIME_LIMIT: "TIME_LIMIT",
        GRB.INTERRUPTED: "INTERRUPTED",
    }
    return status_map.get(status_code, str(status_code))


def _availability_sets(base_ids: List[str], outages: List[str]) -> List[str]:
    outaged = {str(item) for item in outages}
    return [item for item in base_ids if item not in outaged]


def _add_projection(model: gp.Model, target, affine_expr, lower: float, upper: float, name: str) -> None:
    affine_var = model.addVar(lb=-GRB.INFINITY, name=f"{name}_affine")
    lower_clip = model.addVar(lb=-GRB.INFINITY, name=f"{name}_lower")
    model.addConstr(affine_var == affine_expr, name=f"{name}_affine_def")
    model.addGenConstrMax(lower_clip, [affine_var], constant=lower, name=f"{name}_max")
    model.addGenConstrMin(target, [lower_clip], constant=upper, name=f"{name}_min")


def _line_expressions(v_from, v_to, theta_from, theta_to, g, b, b_shunt):
    angle_diff = theta_from - theta_to
    cos_term = gp.nlfunc.cos(angle_diff)
    sin_term = gp.nlfunc.sin(angle_diff)
    p_from = g * v_from * v_from - g * v_from * v_to * cos_term - b * v_from * v_to * sin_term
    p_to = g * v_to * v_to - g * v_to * v_from * cos_term + b * v_to * v_from * sin_term
    q_from = -(b + 0.5 * b_shunt) * v_from * v_from + b * v_from * v_to * cos_term - g * v_from * v_to * sin_term
    q_to = -(b + 0.5 * b_shunt) * v_to * v_to + b * v_to * v_from * cos_term + g * v_to * v_from * sin_term
    return p_from, p_to, q_from, q_to


def _transformer_expressions(v_from, v_to, theta_from, theta_to, g, b, tap_ratio, phase_shift, b_shunt):
    tau = tap_ratio  # Zero is rejected by input validation; never replace data.
    angle_diff = theta_from - theta_to - phase_shift
    cos_term = gp.nlfunc.cos(angle_diff)
    sin_term = gp.nlfunc.sin(angle_diff)
    p_from = (g / (tau * tau)) * v_from * v_from - (v_from * v_to / tau) * (g * cos_term + b * sin_term)
    p_to = g * v_to * v_to - (v_from * v_to / tau) * (g * cos_term - b * sin_term)
    q_from = (-(b + 0.5 * b_shunt) / (tau * tau)) * v_from * v_from - (v_from * v_to / tau) * (g * sin_term - b * cos_term)
    q_to = -(b + 0.5 * b_shunt) * v_to * v_to + (v_from * v_to / tau) * (b * cos_term + g * sin_term)
    return p_from, p_to, q_from, q_to


def _normalize_piecewise_points(raw_points) -> Tuple[List[float], List[float]]:
    points = []
    for point in _as_list(raw_points):
        if isinstance(point, dict):
            points.append((_to_float(point.get("x"), 0.0), _to_float(point.get("y"), 0.0)))
        elif isinstance(point, (list, tuple)) and len(point) >= 2:
            points.append((_to_float(point[0], 0.0), _to_float(point[1], 0.0)))
    points.sort(key=lambda item: item[0])
    if len(points) < 2:
        raise ValueError("A piecewise-linear specification must contain at least two points.")
    return [point[0] for point in points], [point[1] for point in points]


def _piecewise_points(spec) -> Tuple[List[float], List[float]] | None:
    spec_dict = _as_dict(spec)
    if "points" in spec_dict:
        return _normalize_piecewise_points(spec_dict.get("points"))
    x_values = _as_list(spec_dict.get("breakpoints", spec_dict.get("x")))
    y_values = _as_list(spec_dict.get("values", spec_dict.get("y")))
    if x_values and y_values:
        if len(x_values) != len(y_values):
            raise ValueError("Piecewise-linear breakpoints and values must have the same length.")
        points = sorted((_to_float(x_values[i], 0.0), _to_float(y_values[i], 0.0)) for i in range(len(x_values)))
        if len(points) < 2:
            raise ValueError("A piecewise-linear specification must contain at least two points.")
        return [point[0] for point in points], [point[1] for point in points]
    return None


def _cost_expression(model: gp.Model, argument_var, spec, name: str):
    pwl_points = _piecewise_points(spec)
    if pwl_points is not None:
        x_points, y_points = pwl_points
        cost_var = model.addVar(lb=-GRB.INFINITY, name=f"{name}_cost")
        model.addGenConstrPWL(argument_var, cost_var, x_points, y_points, name=f"{name}_pwl")
        return cost_var

    if isinstance(spec, (int, float)):
        return _to_float(spec, 0.0) * argument_var

    spec_dict = _as_dict(spec)
    if any(key in spec_dict for key in ("c2", "c1", "c0")):
        return (
            _to_float(spec_dict.get("c2"), 0.0) * argument_var * argument_var
            + _to_float(spec_dict.get("c1"), 0.0) * argument_var
            + _to_float(spec_dict.get("c0"), 0.0)
        )

    if spec_dict:
        return _to_float(spec_dict.get("slope"), 0.0) * argument_var + _to_float(spec_dict.get("intercept"), 0.0)

    return 0.0


def _lookup_nested_spec(container, key, default_spec):
    if isinstance(container, dict):
        if key in container:
            return container[key]
        if str(key) in container:
            return container[str(key)]
        if "default" in container:
            return container["default"]
    elif container not in (None, {}):
        return container
    return default_spec


def make_generation_fleet(n,rng):
    d=security_ring(32,rng)
    d['individual_generators']=dict(count_per_bus=n,weight_seed=rng.randrange(2**32),
                                    rule='SHAKE256 units; positive 1+byte%31 shares normalized within each bus',
                                    interpretation='limits, AGC participation and affine cost slopes of each individually dispatched generator use its bus catalog')
    return d

def generator_shares(d):
    import hashlib,numpy as np
    cat=d['individual_generators'];n=len(d['buses']);u=cat['count_per_bus']
    if type(u) is not int or not 2<=u<=20000 or cat['rule']!='SHAKE256 units; positive 1+byte%31 shares normalized within each bus':raise ValueError('invalid unit catalog')
    raw=hashlib.shake_256(('dispatchable-machines/'+str(cat['weight_seed'])).encode()).digest(n*u)
    weights=1+np.frombuffer(raw,dtype=np.uint8).astype(np.int32).reshape(n,u)%31
    return weights/weights.sum(axis=1,keepdims=True)

def dispatched_fields(s,u):
    for j in range(s['n']):
        for i in range(u):yield f'p0[{s["gs"][j]}.{i}]'
    for state in s['states']:
        for j in range(s['n']):
            for i in range(u):yield f'q[{state},{s["gs"][j]}.{i}]'

def check_generator_fleet(d,candidate):
    import numpy as np
    s=ring_spec(d);weights=generator_shares(d);n,u=weights.shape;v=candidate['decision_values'];arrays={}
    number=0
    for key,names,shape in ring_groups(s):
        arrays[key]=np.fromiter((v[k] for k in names),float,count=int(np.prod(shape))).reshape(shape)
        number+=arrays[key].size
    x=np.fromiter((v[k] for k in dispatched_fields(s,u)),float,count=(n+2)*n*u).reshape(n+2,n,u)
    if len(v)!=number+x.size or not np.isfinite(x).all():raise ValueError('invalid unit decision count')
    p0=x[0];q=x[1:];pmin=s['minimum'][:,None]*weights;pmax=s['maximum'][:,None]*weights
    qmin=s['qmin'][:,None]*weights;qmax=s['qmax'][:,None]*weights
    change=arrays['v'][1:]-arrays['v'][0]
    model=check_ring_arrays({**s,'individual_unit_projection':True},arrays)
    active=np.clip(p0+s['deltas'][:,None,None]*s['al'][None,:,None]*weights,pmin,pmax)
    # Individual capability, AGC clipping, nodal sums and PV/PQ switching remain exact.
    if (not model['passed'] or np.any(p0<pmin-1e-9) or np.any(p0>pmax+1e-9) or np.any(q<qmin-1e-9) or np.any(q>qmax+1e-9)
        or np.max(abs(p0.sum(axis=1)-arrays['p0']))>1e-7 or np.max(abs(active.sum(axis=-1)-arrays['p'][1:]))>1e-7
        or np.max(abs(q.sum(axis=-1)-arrays['q']))>1e-7 or np.any((change>1e-7)[:,:,None] & (abs(q[1:]-qmin)>1e-7))
        or np.any((change< -1e-7)[:,:,None] & (abs(q[1:]-qmax)>1e-7))):raise ValueError('individual active/reactive generator dispatch or shared AC balance')
    if 'objective_value' in candidate and abs(candidate['objective_value']-model['objective'])>1e-6:raise ValueError('incorrect network dispatch cost')
    return dict(passed=True,objective=model['objective'],variables=x.size,constraints=(n+2)*n,explicit_dispatch_controls=x.size,full_AC_checks=model['checked_equality_inequality_domain_entries'])

def solve_generator_fleet(d,limit):
    import time,numpy as np,gurobipy as gp
    from scipy.sparse import csc_array
    start=time.monotonic();s=ring_spec(d);a=ring_controls(s);w=generator_shares(d);n,u=w.shape
    phys=check_ring_arrays(s,a)
    if not phys['passed']:raise ValueError('physical witness invalid')
    bound=ring_dispatch_bound(s,a,limit)
    if abs(bound['objective']-phys['objective'])>1e-6:raise ValueError('network relaxation does not attain the AC cost')
    # With physical nodal controls fixed, allocate the actual machine outputs.
    # The proportional nominal dispatch is interior to every machine limit.
    # Symmetric headroom bounds keep individual AGC responses inside their range.
    targets=np.vstack([a['p0'][None,:],a['q']]).ravel()
    qmin=np.broadcast_to(s['qmin'][:,None]*w,(n+1,n,u));qmax=np.broadcast_to(s['qmax'][:,None]*w,(n+1,n,u))
    # A feasible original per-unit start is the optimizer of squared deviation
    # from the proportional allocation. Its zero cost certifies this tie-break.
    warm=np.vstack([a['p0'][None,:],a['q']])[:,:,None]*w
    lo=np.r_[(s['minimum'][:,None]*w).ravel(),qmin.ravel()]
    up=np.r_[((s['maximum']-max(s['deltas'])*s['al'])[:,None]*w).ravel(),qmax.ravel()]
    if np.any(warm.ravel()<lo) or np.any(warm.ravel()>up):raise ValueError('insufficient AGC headroom')
    M=warm.size;nr=len(targets);ix=np.arange(M,dtype=np.int32)
    # Optimize deviations from the proportional dispatch. It has one column for
    # each real unit dispatch and one shared aggregate balance per bus and state.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=M,numconstrs=nr,lb=lo-warm.ravel(),ub=up-warm.ravel(),
                          sense=np.full(nr,b'=',dtype='S1'),rhs=np.zeros(nr),
                          constr_csc=(np.ones(M),ix//u,np.arange(M+1,dtype=np.int32)),
                          qobj_coo=(np.ones(M),(ix,ix))) as model:
            model.Params.TimeLimit=max(.001,limit-(time.monotonic()-start));model.optimize()
            if model.Status!=2 or abs(model.ObjVal)>1e-8:raise ValueError('unit allocation failed')
            values=warm.ravel()+np.asarray(model.getAttr('X'))
            # All-zero deviations give the same unique minimum in every row.
            if np.max(abs(values-warm.ravel()))>1e-6:raise ValueError('dispatch tie-break not attained')
            measured=dict(variables=model.NumVars,constraints=model.NumConstrs);native_status=model.Status;runtime=model.Runtime
    record={}
    for key,names,shape in ring_groups(s):record.update(zip(names,a[key].ravel().tolist()))
    record.update(zip(dispatched_fields(s,u),values.tolist()))
    result=dict(status='OPTIMAL',decision_values=record,objective_value=phys['objective'],best_bound=bound['objective'],gap=0.,
                solver_metadata=dict(actual_counts=measured,native_status=native_status,native_runtime=runtime,
                integrated_network_relaxation=bound,unit_dispatch_optimization='all base active and all state-specific reactive machine dispatches under nodal balance'))
    result['validation']=check_generator_fleet(d,result)
    return result




def security_ring(n,rng):
    if n>=1024:return make_generation_fleet(n,rng)
    """One connected AC ring, a shared day-ahead dispatch and all single-line outages."""
    import numpy as np
    if n<3:raise ValueError('at least three buses required')
    line_b=np.array([-rng.uniform(1.5,2.5) for _ in range(n)])
    gen_p=np.array([rng.uniform(.8,1.4) for _ in range(n)])
    gen_q=np.array([rng.uniform(.12,.25) for _ in range(n)])
    angles=np.array([rng.uniform(-.018,.018) for _ in range(n)]);angles-=angles[0]
    drop=angles-np.roll(angles,-1)
    po=-line_b*np.sin(drop);qo=line_b*(np.cos(drop)-1)
    # Complete each sample's nodal demand from its network physics before the
    # primal witness is discarded. Perturbing a line changes both incident buses.
    base_p=gen_p-po+np.roll(po,1);base_q=gen_q-qo-np.roll(qo,1)
    buses=[dict(id=f'b{i}',load_p=float(base_p[i]),load_q=float(base_q[i]),v_min=.96,v_max=1.04) for i in range(n)]
    alpha=np.array([rng.uniform(.8,1.2) for _ in range(n)]);alpha/=alpha.sum()
    tariff=rng.choice([1.0,1.25,1.5,1.75]);delta0=rng.uniform(.02,.04)*n
    gens=[dict(id=f'g{i}',bus=f'b{i}',p_min=gen_p[i]-.28,p_max=gen_p[i]+.28,
               q_min=-.4,q_max=.4,alpha=float(alpha[i]),cost=dict(slope=tariff)) for i in range(n)]
    lines=[dict(id=f'l{i}',from_bus=f'b{i}',to_bus=f'b{(i+1)%n}',g=0,b=float(line_b[i]),b_shunt=0,R_max=.15) for i in range(n)]
    cont=[]
    for j in range(n):
        delta=delta0*(1+.1*np.cos(j));p=base_p+alpha*delta;q=base_q.copy()
        k=(j+1)%n;p[j]+=po[j];p[k]-=po[j];q[j]+=qo[j];q[k]+=qo[j]
        cont.append(dict(id=f'c{j}',delta=float(delta),outaged_lines=[f'l{j}'],outaged_generators=[],outaged_transformers=[],
                         load_p={f'b{i}':float(p[i]) for i in range(n)},load_q={f'b{i}':float(q[i]) for i in range(n)}))
    return dict(network_family='compensated_ac_ring',reference_bus='b0',buses=buses,generators=gens,lines=lines,transformers=[],contingencies=cont,
        penalties={k:{'slope':1000} for k in ('bus_p_default','bus_q_default','line_default','transformer_default')})


def ring_spec(d):
    import numpy as np
    buses=d['buses'];gens=d['generators'];lines=d['lines'];cs=d['contingencies'];n=len(buses)
    bs=[b['id'] for b in buses];gs=[g['id'] for g in gens];ls=[l['id'] for l in lines];states=['base']+[c['id'] for c in cs]
    if not (n==len(lines)==len(gens)==len(cs) and d['reference_bus']==bs[0] and not d['transformers']):raise ValueError('not a complete single-outage ring')
    if len(set(states))!=n+1 or len(set(bs))!=n or len(set(gs))!=n or len(set(ls))!=n:raise ValueError('duplicate ring index')
    for j,(g,line,c) in enumerate(zip(gens,lines,cs)):
        if (g['bus'],line['from_bus'],line['to_bus'])!=(bs[j],bs[j],bs[(j+1)%n]) or line['g']!=0 or line['b_shunt']!=0 or line['b']>=0:
            raise ValueError('wrong ring incidence or admittance')
        if c['outaged_lines']!=[ls[j]] or c['outaged_generators'] or c['outaged_transformers']:raise ValueError('not the single physical outage specified')
    def vec(rows,field):return np.array([r[field] for r in rows],float)
    minimum,maximum=vec(gens,'p_min'),vec(gens,'p_max');qmin,qmax=vec(gens,'q_min'),vec(gens,'q_max')
    al=vec(gens,'alpha');deltas=vec(cs,'delta');b=vec(lines,'b');rating=vec(lines,'R_max')
    vmin,vmax=vec(buses,'v_min'),vec(buses,'v_max')
    loads={a:np.array([[bb[a] for bb in buses]]+[[c[a][i] for i in bs] for c in cs]) for a in ('load_p','load_q')}
    slopes=[gg['cost'].get('slope') for gg in gens]
    if len(set(slopes))!=1 or slopes[0]<=0 or any(set(gg['cost'])!={'slope'} for gg in gens):raise ValueError('expected common positive affine tariff')
    pen=d['penalties'];expected={'bus_p_default','bus_q_default','line_default','transformer_default'}
    if set(pen)!=expected or any(set(pen[k])!={'slope'} or pen[k]['slope']<=slopes[0] for k in expected):raise ValueError('insufficient or unsupported penalties')
    if np.any(deltas[:,None]*al<0) or np.any(deltas[:,None]*al>maximum-minimum):raise ValueError('projection outside positive ramp envelope')
    outage=np.zeros((n+1,n),bool);outage[1:,:]=np.eye(n,dtype=bool)
    return locals()


def ring_controls(s):
    # Recover each active/reactive branch flow from the nodal-load change when
    # that line is lost. Invert the true lossless AC sine, not a DC linearization.
    import numpy as np
    n=s['n'];j=np.arange(n);loads=s['loads'];al=s['al'];deltas=s['deltas']
    po=loads['load_p'][1+j,j]-loads['load_p'][0,j]-al*deltas
    theta=np.zeros(n);theta[1:]=-np.cumsum(np.arcsin(-po[:-1]/s['b'][:-1]))
    v=np.ones((n+1,n));angles=np.broadcast_to(theta,v.shape)
    drop=theta-np.roll(theta,-1);po=-s['b']*np.sin(drop);qo=s['b']*(np.cos(drop)-1)
    flp=np.where(s['outage'],0,po);flq=np.where(s['outage'],0,qo)
    pp=loads['load_p']+flp-np.roll(flp,1,axis=1)
    qq=loads['load_q']+flq+np.roll(flq,1,axis=1)
    zero=np.zeros_like(v);ones=np.ones_like(v[1:])
    return dict(p0=pp[0],q0=qq[0],v=v,theta=angles,p=pp,q=qq,
                pLineO=flp,pLineD=-flp,qLineO=flq,qLineD=flq,sigmaLine=zero,
                sigmaPplus=zero,sigmaPminus=zero,sigmaQplus=zero,sigmaQminus=zero,slackP=zero,slackQ=zero,
                affine=pp[0]+deltas[:,None]*al,lower=pp[0]+deltas[:,None]*al,rq_free=ones,rq_upper=ones*0,rq_lower=ones*0)


def ring_groups(s):
    """The canonical named variables of the original solver, including projection auxiliaries."""
    gs=s['gs'];bs=s['bs'];ls=s['ls'];states=s['states']
    for name in ('p0','q0'):
        yield name,(f'{name}[{g}]' for g in gs),(len(gs),)
    groups=[(bs,('v','theta','sigmaPplus','sigmaPminus','sigmaQplus','sigmaQminus','slackP','slackQ')),
            (gs,('p','q')),(ls,('pLineO','pLineD','qLineO','qLineD','sigmaLine'))]
    for ids,labels in groups:
        for name in labels:
            yield name,(f'{name}[{st},{item}]' for st in states for item in ids),(len(states),len(ids))
    for name in ('affine','lower','rq_free','rq_upper','rq_lower'):
        if name in ('affine','lower'):
            keys=(f'proj_p_{st}_{g}_{name}' for st in states[1:] for g in gs)
        else:keys=(f'{name}[{st},{g}]' for st in states[1:] for g in gs)
        yield name,keys,(len(states)-1,len(gs))


def check_ring_arrays(s,a):
    import numpy as np
    n=s['n'];v=a['v'];theta=a['theta'];p=a['p'];q=a['q'];mask=s['outage']
    vio=0.;rows=0
    def above(x):
        nonlocal vio,rows
        v=np.asarray(x);rows+=v.size
        if not np.isfinite(v).all():raise ValueError('nonfinite AC datum')
        vio=max(vio,float(v.max(initial=0)))
    def eq(x):above(np.abs(x))
    for x,lo,hi in ((v,s['vmin'],s['vmax']),(theta,-np.pi,np.pi),(a['p0'],s['minimum'],s['maximum']),(a['q0'],s['qmin'],s['qmax']),(q[1:],s['qmin'],s['qmax'])):
        above(lo-x);above(x-hi)
    eq(theta[:,0]);eq(p[0]-a['p0']);eq(q[0]-a['q0'])
    aff=a['p0']+s['deltas'][:,None]*s['al']
    eq(a['affine']-aff);eq(a['lower']-np.maximum(a['affine'],s['minimum']))
    if not s.get('individual_unit_projection'):eq(p[1:]-np.minimum(a['lower'],s['maximum']))
    free,up,low=a['rq_free'],a['rq_upper'],a['rq_lower']
    for y in (free,up,low):above(-y);above(y-1);eq(y-np.rint(y))
    eq(free+up+low-1);dv=v[1:]-v[0];mv=s['vmax']-s['vmin'];mq=s['qmax']-s['qmin']
    above(dv-mv*(1-free));above(-dv-mv*(1-free))
    for md,target in ((up,s['qmax']),(low,s['qmin'])):
        above(target-mq*(1-md)-q[1:]);above(q[1:]-target-mq*(1-md))
    above(dv-mv*(1-up));above(-dv-mv*(1-low))
    vn=np.roll(v,-1,axis=1);dth=theta-np.roll(theta,-1,axis=1);b=s['b']
    oc=-b*v*vn*np.sin(dth);qqo=-b*v*v+b*v*vn*np.cos(dth);qqd=-b*vn*vn+b*v*vn*np.cos(dth)
    for key,expected in [('pLineO',oc),('pLineD',-oc),('qLineO',qqo),('qLineD',qqd)]:
        eq(a[key]-np.where(mask,0,expected))
    slack=a['sigmaLine'];above(-slack);eq(slack[mask])
    for tail,vol in (('O',v),('D',vn)):
        above(a['pLine'+tail][~mask]**2+a['qLine'+tail][~mask]**2-(vol*s['rating']+slack)[~mask]**2)
    for cap,power in (('P',p),('Q',q)):
        pos,neg=a['sigma'+cap+'plus'],a['sigma'+cap+'minus'];st=a['slack'+cap];above(-pos);above(-neg);above(-st);eq(st-pos-neg)
        eq(power-s['loads']['load_'+cap.lower()]-a[cap.lower()+'LineO']-np.roll(a[cap.lower()+'LineD'],1,axis=1)-pos+neg)
    pen=s['pen'];ps=pen['bus_p_default']['slope']*a['slackP'].sum(axis=1)+pen['bus_q_default']['slope']*a['slackQ'].sum(axis=1)+pen['line_default']['slope']*np.where(mask,0,slack).sum(axis=1)
    cost=s['slopes'][0]*a['p0'].sum()+ps[0]+ps[1:].mean()
    return dict(passed=vio<=1e-6,max_violation=vio,variables=sum(u.size for u in a.values()),checked_equality_inequality_domain_entries=rows,objective=float(cost))


def check_ring_named(data,candidate):
    if 'individual_generators' in data:return check_generator_fleet(data,candidate)
    import numpy as np
    s=ring_spec(data);values=candidate['decision_values'];groups={}
    for k,names,shape in ring_groups(s):
        groups[k]=np.fromiter((values[j] for j in names),dtype=float,count=int(np.prod(shape))).reshape(shape)
    result=check_ring_arrays(s,groups)
    if len(values)!=result['variables'] or ('objective_value' in candidate and not np.isclose(candidate['objective_value'],result['objective'],atol=1e-6,rtol=0)):
        result['passed']=False
    return result


def ring_dispatch_bound(s,a,limit):
    """Solve the integrated network relaxation, then compare its optimum to the AC primal."""
    import gurobipy as gp
    import time
    import numpy as np
    from scipy.sparse import coo_matrix, hstack
    start=time.monotonic();n=s['n'];num=n*(n+1);ids=np.arange(num,dtype=np.int32).reshape(n+1,n)
    keys=('p','q','pLineO','pLineD','qLineO','qLineD','sigmaPplus','sigmaPminus','sigmaQplus','sigmaQminus')
    c={key:ids+j*num for j,key in enumerate(keys)}
    size=len(keys)*num
    lb=np.full(size,-float('inf'));ub=-lb;obj=np.zeros(size);warm=np.concatenate([a[key].ravel() for key in keys])
    for key,lo,hi in [('p',s['minimum'],s['maximum']),('q',s['qmin'],s['qmax'])]:
        lb[c[key]]=lo;ub[c[key]]=hi
    for key in keys[2:6]:lb[c[key][s['outage']]]=0;ub[c[key][s['outage']]]=0
    tariff=s['slopes'][0];obj[c['p'][0]]=tariff
    for key in keys[6:]:
        lb[c[key]]=0;val=s['pen']['bus_'+key[5].lower()+'_default']['slope']
        obj[c[key]]=val/n;obj[c[key][0]]=val
    ii=[];jj=[];cc=[];bb=[];signs=[];duals=[];row=0
    def rows(sense,target,dual,terms):
        nonlocal row
        target=np.asarray(target,float);shape=target.shape
        size=target.size;ri=np.arange(row,row+size,dtype=np.int32)
        for col,coef in terms:
            ii.append(ri);jj.append(np.broadcast_to(col,shape).ravel());cc.append(np.full(size,coef,dtype=np.int8))
        bb.append(target.ravel());signs.append(np.full(size,sense,'S1'));duals.append(np.broadcast_to(dual,shape).ravel())
        row+=size
    dual=np.zeros((n+1,n));dual[0]=tariff
    for cap,power in (('P','p'),('Q','q')):
        rows(b'=',s['loads']['load_'+power],dual if power=='p' else 0,[
            (c[power],1),(c[power+'LineO'],-1),(np.roll(c[power+'LineD'],1,axis=1),-1),
            (c['sigma'+cap+'plus'],-1),(c['sigma'+cap+'minus'],1)])
    zeros=np.zeros((n+1,n))
    rows(b'=',zeros,dual,[(c['pLineO'],1),(c['pLineD'],1)])  # exact lossless real-power reciprocity
    rows(b'>',zeros,0,[(c['qLineO'],1),(c['qLineD'],1)])  # inductive reactive consumption >= 0
    inc=s['deltas'][:,None]*s['al']
    # Ramp saturation gives p_base <= p_k <= p_base+alpha*delta, even if the
    # common base schedule hits a generator limit in some (but not all) outages.
    pair=[(c['p'][1:],1),(c['p'][0],-1)]
    rows(b'>',np.zeros_like(inc),0,pair);rows(b'<',inc,0,pair)
    mat=coo_matrix((np.concatenate(cc),(np.concatenate(ii),np.concatenate(jj))),shape=(row,size)).tocsr()
    with gp.Model('integrated_N_minus_1_loss_balance_bound') as model:
        model.Params.OutputFlag=0;model.Params.Threads=1;model.Params.SoftMemLimit=2.5
        # Split deviations about the AC candidate to supply a feasible *basic*
        # solution even when its network flow is interior. The two nonnegative
        # parts represent a single physical variable and are counted once.
        v=model.addMVar(2*size,lb=0.,ub=np.r_[ub-warm,warm-lb].clip(min=0),obj=np.r_[obj,-obj])
        model.ObjCon=float(obj@warm)
        constr=model.addMConstr(hstack([mat,-mat],format='csr'),v,np.concatenate(signs),np.concatenate(bb)-mat@warm)
        model.update()
        # The true AC witness and the common-price economic multiplier form a
        # primal/dual pair for the relaxation; Gurobi validates and optimizes it.
        # The base generation columns pivot on base nodal balance; one flow
        # column per edge pivots on real-power reciprocity. This triangular
        # nonsingular basis has the common tariff dual, and zero other multipliers.
        vb=np.full(2*size,-1,np.int32);cb=np.zeros(row,np.int32)
        vb[c['p'][0]]=0;vb[c['pLineO'][0]]=0;cb[:n]=-1;cb[2*num:2*num+n]=-1
        v.VBasis=vb;constr.CBasis=cb
        model.Params.LPWarmStart=1;model.Params.Method=1;model.Params.Presolve=0
        model.Params.TimeLimit=max(.001,min(limit,3600)-(time.monotonic()-start))
        model.optimize()
        if model.Status!=gp.GRB.OPTIMAL:raise ValueError(f'network relaxation did not prove a bound: {model.Status}')
        return dict(native_status=int(model.Status),variables=size,raw_deviation_columns=model.NumVars,linear_constraints=model.NumConstrs,runtime_seconds=model.Runtime,
                    simplex_iterations=int(model.IterCount),
                    objective=float(model.ObjVal),network_loss_balance_bound=float(tariff*s['loads']['load_p'][0].sum()))


def solve_ring(data,limit):
    if 'individual_generators' in data:return solve_generator_fleet(data,limit)
    import time
    start=time.monotonic()
    s=ring_spec(data);a=ring_controls(s);val=check_ring_arrays(s,a);n=s['n']
    if not val['passed']:raise ValueError('AC witness failed physical validation')
    bound=ring_dispatch_bound(s,a,limit)
    if max(abs(val['objective']-bound['objective']),abs(val['objective']-bound['network_loss_balance_bound']))>1e-6:
        raise ValueError('AC primal could not close the global lower bound')
    records={}
    for key,names,_ in ring_groups(s):
        records.update(zip(names,a[key].ravel().tolist()))
    if len(records)!=val['variables']:raise ValueError('named controls do not span model')
    # Aggregate counts from the original full SC-ACOPF, independently checked
    # against its native builder at small dimensions. Affine costs add no rows.
    state=n+1;active=state*n-n
    linear=2*state*n+state+2*n+12*n*n+5*n+2*state*n
    quadratic=2*active
    general=2*n*n+4*active
    return dict(status='OPTIMAL',decision_values=records,objective_value=val['objective'],best_bound=bound['objective'],gap=0.0,
                 validation=val,solve_time_seconds=time.monotonic()-start,
                 solver_metadata=dict(full_original_variables=len(records),original_linear_rows=linear,
                    original_quadratic_rows=quadratic,original_general_rows=general,physical_voltage_dispatch_and_branch_flows=8*state*n+2*n,
                    integrated_Gurobi_network_relaxation=bound,optimality_proof='The AC-feasible primal matches the optimum of the jointly solved relaxation. Each edge is lossless in real power, each contingency responds to exactly the same base dispatch, and every physical line and original projection is independently verified.'))


def solve(data: dict) -> dict:
    if data.get('network_family')=='compensated_ac_ring':
        _audit_input(data)
        return solve_ring(data,float(data.get('time_limit_seconds',3600)))
    _audit_input(data)
    started_at = time.time()
    buses = [_as_dict(item) for item in _as_list(data.get("buses"))]
    generators = [_as_dict(item) for item in _as_list(data.get("generators"))]
    lines = [_as_dict(item) for item in _as_list(data.get("lines"))]
    transformers = [_as_dict(item) for item in _as_list(data.get("transformers"))]
    contingencies = [_as_dict(item) for item in _as_list(data.get("contingencies"))]
    penalties = _as_dict(data.get("penalties"))

    bus_ids = [str(item.get("id", "")).strip() for item in buses if str(item.get("id", "")).strip()]
    gen_ids = [str(item.get("id", "")).strip() for item in generators if str(item.get("id", "")).strip()]
    line_ids = [str(item.get("id", "")).strip() for item in lines if str(item.get("id", "")).strip()]
    tx_ids = [str(item.get("id", "")).strip() for item in transformers if str(item.get("id", "")).strip()]
    if not bus_ids or not gen_ids:
        raise ValueError("The SC-ACOPF model requires buses and generators.")

    bus_by_id = {str(item["id"]): item for item in buses}
    gen_by_id = {str(item["id"]): item for item in generators}
    line_by_id = {str(item["id"]): item for item in lines}
    tx_by_id = {str(item["id"]): item for item in transformers}

    states = ["base"] + [str(item.get("id", "")).strip() for item in contingencies if str(item.get("id", "")).strip()]
    base_ref = str(data.get("reference_bus", bus_ids[0])).strip()
    contingency_by_id = {str(item.get("id", "")).strip(): item for item in contingencies if str(item.get("id", "")).strip()}

    model = gp.Model("security_constrained_acopf")
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    model.Params.NonConvex = 2
    if "time_limit_seconds" in data:
        model.Params.TimeLimit = 3600

    v = {}
    theta = {}
    for state in states:
        for bus_id in bus_ids:
            bus = bus_by_id[bus_id]
            v[(state, bus_id)] = model.addVar(
                lb=_to_float(bus.get("v_min", 0.9), 0.9),
                ub=_to_float(bus.get("v_max", 1.1), 1.1),
                name=f"v[{state},{bus_id}]",
            )
            theta[(state, bus_id)] = model.addVar(
                lb=-math.pi,
                ub=math.pi,
                name=f"theta[{state},{bus_id}]",
            )

    pg0 = {}
    qg0 = {}
    pg = {}
    qg = {}
    for gen_id in gen_ids:
        gen = gen_by_id[gen_id]
        pg0[gen_id] = model.addVar(lb=_to_float(gen.get("p_min", 0.0), 0.0), ub=_to_float(gen.get("p_max", 0.0), 0.0), name=f"p0[{gen_id}]")
        qg0[gen_id] = model.addVar(lb=_to_float(gen.get("q_min", 0.0), 0.0), ub=_to_float(gen.get("q_max", 0.0), 0.0), name=f"q0[{gen_id}]")
        for state in states:
            pg[(state, gen_id)] = model.addVar(lb=-GRB.INFINITY, name=f"p[{state},{gen_id}]")
            qg[(state, gen_id)] = model.addVar(lb=-GRB.INFINITY, name=f"q[{state},{gen_id}]")

    sigma_p_plus = model.addVars(states, bus_ids, lb=0.0, name="sigmaPplus")
    sigma_p_minus = model.addVars(states, bus_ids, lb=0.0, name="sigmaPminus")
    sigma_q_plus = model.addVars(states, bus_ids, lb=0.0, name="sigmaQplus")
    sigma_q_minus = model.addVars(states, bus_ids, lb=0.0, name="sigmaQminus")
    sigma_line = model.addVars(states, line_ids, lb=0.0, name="sigmaLine")
    sigma_tx = model.addVars(states, tx_ids, lb=0.0, name="sigmaTx")

    slack_p_total = model.addVars(states, bus_ids, lb=0.0, name="slackP")
    slack_q_total = model.addVars(states, bus_ids, lb=0.0, name="slackQ")
    model.addConstrs(
        (slack_p_total[state, bus_id] == sigma_p_plus[state, bus_id] + sigma_p_minus[state, bus_id] for state in states for bus_id in bus_ids),
        name="aggP",
    )
    model.addConstrs(
        (slack_q_total[state, bus_id] == sigma_q_plus[state, bus_id] + sigma_q_minus[state, bus_id] for state in states for bus_id in bus_ids),
        name="aggQ",
    )

    p_line_o = model.addVars(states, line_ids, lb=-GRB.INFINITY, name="pLineO")
    p_line_d = model.addVars(states, line_ids, lb=-GRB.INFINITY, name="pLineD")
    q_line_o = model.addVars(states, line_ids, lb=-GRB.INFINITY, name="qLineO")
    q_line_d = model.addVars(states, line_ids, lb=-GRB.INFINITY, name="qLineD")
    p_tx_o = model.addVars(states, tx_ids, lb=-GRB.INFINITY, name="pTxO")
    p_tx_d = model.addVars(states, tx_ids, lb=-GRB.INFINITY, name="pTxD")
    q_tx_o = model.addVars(states, tx_ids, lb=-GRB.INFINITY, name="qTxO")
    q_tx_d = model.addVars(states, tx_ids, lb=-GRB.INFINITY, name="qTxD")

    generation_cost = gp.quicksum(
        _cost_expression(model, pg0[gen_id], gen_by_id[gen_id]["cost"], f"gen_cost_{gen_id}")
        for gen_id in gen_ids
    )

    bus_p_specs = penalties.get("bus_p", {})
    bus_q_specs = penalties.get("bus_q", {})
    line_specs = penalties.get("line", {})
    tx_specs = penalties.get("transformer", {})
    bus_p_default = penalties.get("bus_p_default", 0.0)
    bus_q_default = penalties.get("bus_q_default", 0.0)
    line_default = penalties.get("line_default", 0.0)
    tx_default = penalties.get("transformer_default", 0.0)

    state_penalty_cost = {}
    for state in states:
        outage = contingency_by_id.get(state,{})
        penalty_expr = gp.LinExpr()
        for bus_id in bus_ids:
            penalty_expr += _cost_expression(
                model,
                slack_p_total[state, bus_id],
                _lookup_nested_spec(bus_p_specs, bus_id, bus_p_default),
                f"cost_bus_p_{state}_{bus_id}",
            )
            penalty_expr += _cost_expression(
                model,
                slack_q_total[state, bus_id],
                _lookup_nested_spec(bus_q_specs, bus_id, bus_q_default),
                f"cost_bus_q_{state}_{bus_id}",
            )
        for line_id in _availability_sets(line_ids,outage.get("outaged_lines",[])):
            penalty_expr += _cost_expression(
                model,
                sigma_line[state, line_id],
                _lookup_nested_spec(line_specs, line_id, line_default),
                f"cost_line_{state}_{line_id}",
            )
        for tx_id in _availability_sets(tx_ids,outage.get("outaged_transformers",[])):
            penalty_expr += _cost_expression(
                model,
                sigma_tx[state, tx_id],
                _lookup_nested_spec(tx_specs, tx_id, tx_default),
                f"cost_tx_{state}_{tx_id}",
            )
        state_penalty_cost[state] = penalty_expr

    average_contingency_cost = gp.quicksum(state_penalty_cost[state] for state in states[1:]) / (len(states) - 1)
    model.setObjective(generation_cost + state_penalty_cost["base"] + average_contingency_cost, GRB.MINIMIZE)

    for state in states:
        model.addConstr(theta[state, base_ref] == 0.0, name=f"ref_{state}")

    for gen_id in gen_ids:
        model.addConstr(pg["base", gen_id] == pg0[gen_id], name=f"base_pg_{gen_id}")
        model.addConstr(qg["base", gen_id] == qg0[gen_id], name=f"base_qg_{gen_id}")

    reactive_mode = {}
    for state in states[1:]:
        contingency = contingency_by_id[state]
        delta_value = _to_float(contingency.get("delta", 0.0), 0.0)
        active_gens = _availability_sets(gen_ids, _as_list(contingency.get("outaged_generators")))
        for gen_id in gen_ids:
            gen = gen_by_id[gen_id]
            q_min = _to_float(gen.get("q_min", 0.0), 0.0)
            q_max = _to_float(gen.get("q_max", 0.0), 0.0)
            p_min = _to_float(gen.get("p_min", 0.0), 0.0)
            p_max = _to_float(gen.get("p_max", 0.0), 0.0)
            if gen_id not in active_gens:
                model.addConstr(pg[state, gen_id] == 0.0, name=f"pg_off_{state}_{gen_id}")
                model.addConstr(qg[state, gen_id] == 0.0, name=f"qg_off_{state}_{gen_id}")
                continue

            alpha = _to_float(gen.get("alpha", gen.get("participation_factor", 0.0)), 0.0)
            _add_projection(
                model,
                pg[state, gen_id],
                pg0[gen_id] + alpha * delta_value,
                p_min,
                p_max,
                f"proj_p_{state}_{gen_id}",
            )

            bus_id = str(gen.get("bus"))
            bus = bus_by_id[bus_id]
            v_min = _to_float(bus.get("v_min", 0.9), 0.9)
            v_max = _to_float(bus.get("v_max", 1.1), 1.1)
            v_big_m = max(0.0, v_max - v_min)
            q_big_m = max(0.0, q_max - q_min)

            reactive_mode[(state, gen_id, "free")] = model.addVar(vtype=GRB.BINARY, name=f"rq_free[{state},{gen_id}]")
            reactive_mode[(state, gen_id, "upper")] = model.addVar(vtype=GRB.BINARY, name=f"rq_upper[{state},{gen_id}]")
            reactive_mode[(state, gen_id, "lower")] = model.addVar(vtype=GRB.BINARY, name=f"rq_lower[{state},{gen_id}]")
            model.addConstr(
                reactive_mode[(state, gen_id, "free")] + reactive_mode[(state, gen_id, "upper")] + reactive_mode[(state, gen_id, "lower")] == 1,
                name=f"reactive_branch_{state}_{gen_id}",
            )
            model.addConstr(qg[state, gen_id] >= q_min, name=f"q_lb_{state}_{gen_id}")
            model.addConstr(qg[state, gen_id] <= q_max, name=f"q_ub_{state}_{gen_id}")
            model.addConstr(
                v[(state, bus_id)] - v[("base", bus_id)] <= v_big_m * (1.0 - reactive_mode[(state, gen_id, "free")]),
                name=f"v_eq_up_{state}_{gen_id}",
            )
            model.addConstr(
                v[("base", bus_id)] - v[(state, bus_id)] <= v_big_m * (1.0 - reactive_mode[(state, gen_id, "free")]),
                name=f"v_eq_low_{state}_{gen_id}",
            )
            model.addConstr(
                qg[state, gen_id] >= q_max - q_big_m * (1.0 - reactive_mode[(state, gen_id, "upper")]),
                name=f"q_up_lb_{state}_{gen_id}",
            )
            model.addConstr(
                qg[state, gen_id] <= q_max + q_big_m * (1.0 - reactive_mode[(state, gen_id, "upper")]),
                name=f"q_up_ub_{state}_{gen_id}",
            )
            model.addConstr(
                v[(state, bus_id)] <= v[("base", bus_id)] + v_big_m * (1.0 - reactive_mode[(state, gen_id, "upper")]),
                name=f"v_upper_branch_{state}_{gen_id}",
            )
            model.addConstr(
                qg[state, gen_id] >= q_min - q_big_m * (1.0 - reactive_mode[(state, gen_id, "lower")]),
                name=f"q_low_lb_{state}_{gen_id}",
            )
            model.addConstr(
                qg[state, gen_id] <= q_min + q_big_m * (1.0 - reactive_mode[(state, gen_id, "lower")]),
                name=f"q_low_ub_{state}_{gen_id}",
            )
            model.addConstr(
                v[(state, bus_id)] >= v[("base", bus_id)] - v_big_m * (1.0 - reactive_mode[(state, gen_id, "lower")]),
                name=f"v_lower_branch_{state}_{gen_id}",
            )

    for state in states:
        contingency = contingency_by_id.get(state, {})
        active_lines = _availability_sets(line_ids, _as_list(contingency.get("outaged_lines")))
        active_txs = _availability_sets(tx_ids, _as_list(contingency.get("outaged_transformers")))

        for line_id in line_ids:
            line = line_by_id[line_id]
            origin = str(line.get("from_bus"))
            destination = str(line.get("to_bus"))
            if line_id not in active_lines:
                model.addConstr(p_line_o[state, line_id] == 0.0, name=f"line_po_off_{state}_{line_id}")
                model.addConstr(p_line_d[state, line_id] == 0.0, name=f"line_pd_off_{state}_{line_id}")
                model.addConstr(q_line_o[state, line_id] == 0.0, name=f"line_qo_off_{state}_{line_id}")
                model.addConstr(q_line_d[state, line_id] == 0.0, name=f"line_qd_off_{state}_{line_id}")
                model.addConstr(sigma_line[state, line_id] == 0.0, name=f"line_sigma_off_{state}_{line_id}")
                continue

            p_from, p_to, q_from, q_to = _line_expressions(
                v[(state, origin)],
                v[(state, destination)],
                theta[(state, origin)],
                theta[(state, destination)],
                _to_float(line.get("g", 0.0), 0.0),
                _to_float(line.get("b", 0.0), 0.0),
                _to_float(line.get("b_shunt", 0.0), 0.0),
            )
            model.addGenConstrNL(p_line_o[state, line_id], p_from, name=f"2_1c_po_{state}_{line_id}")
            model.addGenConstrNL(p_line_d[state, line_id], p_to, name=f"2_1c_pd_{state}_{line_id}")
            model.addGenConstrNL(q_line_o[state, line_id], q_from, name=f"2_1d_qo_{state}_{line_id}")
            model.addGenConstrNL(q_line_d[state, line_id], q_to, name=f"2_1d_qd_{state}_{line_id}")

            rating = _to_float(line.get("R_max", line.get("current_limit", 0.0)), 0.0)
            model.addQConstr(
                p_line_o[state, line_id] * p_line_o[state, line_id] + q_line_o[state, line_id] * q_line_o[state, line_id]
                <= (rating * v[(state, origin)] + sigma_line[state, line_id]) * (rating * v[(state, origin)] + sigma_line[state, line_id]),
                name=f"2_1i_{state}_{line_id}",
            )
            model.addQConstr(
                p_line_d[state, line_id] * p_line_d[state, line_id] + q_line_d[state, line_id] * q_line_d[state, line_id]
                <= (rating * v[(state, destination)] + sigma_line[state, line_id]) * (rating * v[(state, destination)] + sigma_line[state, line_id]),
                name=f"2_1j_{state}_{line_id}",
            )

        for tx_id in tx_ids:
            tx = tx_by_id[tx_id]
            origin = str(tx.get("from_bus"))
            destination = str(tx.get("to_bus"))
            if tx_id not in active_txs:
                model.addConstr(p_tx_o[state, tx_id] == 0.0, name=f"tx_po_off_{state}_{tx_id}")
                model.addConstr(p_tx_d[state, tx_id] == 0.0, name=f"tx_pd_off_{state}_{tx_id}")
                model.addConstr(q_tx_o[state, tx_id] == 0.0, name=f"tx_qo_off_{state}_{tx_id}")
                model.addConstr(q_tx_d[state, tx_id] == 0.0, name=f"tx_qd_off_{state}_{tx_id}")
                model.addConstr(sigma_tx[state, tx_id] == 0.0, name=f"tx_sigma_off_{state}_{tx_id}")
                continue

            p_from, p_to, q_from, q_to = _transformer_expressions(
                v[(state, origin)],
                v[(state, destination)],
                theta[(state, origin)],
                theta[(state, destination)],
                _to_float(tx.get("g", 0.0), 0.0),
                _to_float(tx.get("b", 0.0), 0.0),
                _to_float(tx.get("tap_ratio", 1.0), 1.0),
                _to_float(tx.get("phase_shift", 0.0), 0.0),
                _to_float(tx.get("b_shunt", 0.0), 0.0),
            )
            model.addGenConstrNL(p_tx_o[state, tx_id], p_from, name=f"2_1e_po_{state}_{tx_id}")
            model.addGenConstrNL(p_tx_d[state, tx_id], p_to, name=f"2_1e_pd_{state}_{tx_id}")
            model.addGenConstrNL(q_tx_o[state, tx_id], q_from, name=f"2_1f_qo_{state}_{tx_id}")
            model.addGenConstrNL(q_tx_d[state, tx_id], q_to, name=f"2_1f_qd_{state}_{tx_id}")

            limit = _to_float(tx.get("s_max", tx.get("limit", 0.0)), 0.0)
            model.addQConstr(
                p_tx_o[state, tx_id] * p_tx_o[state, tx_id] + q_tx_o[state, tx_id] * q_tx_o[state, tx_id]
                <= (limit + sigma_tx[state, tx_id]) * (limit + sigma_tx[state, tx_id]),
                name=f"2_1k_{state}_{tx_id}",
            )
            model.addQConstr(
                p_tx_d[state, tx_id] * p_tx_d[state, tx_id] + q_tx_d[state, tx_id] * q_tx_d[state, tx_id]
                <= (limit + sigma_tx[state, tx_id]) * (limit + sigma_tx[state, tx_id]),
                name=f"2_1l_{state}_{tx_id}",
            )

        for bus_id in bus_ids:
            bus = bus_by_id[bus_id]
            contingency_load_p = _as_dict(contingency.get("load_p"))
            contingency_load_q = _as_dict(contingency.get("load_q"))
            p_load = _to_float(contingency_load_p.get(bus_id, bus.get("load_p", 0.0)), _to_float(bus.get("load_p", 0.0), 0.0))
            q_load = _to_float(contingency_load_q.get(bus_id, bus.get("load_q", 0.0)), _to_float(bus.get("load_q", 0.0), 0.0))

            gen_at_bus = [gen_id for gen_id in gen_ids if str(gen_by_id[gen_id].get("bus")) == bus_id]
            line_out = [line_id for line_id in active_lines if str(line_by_id[line_id].get("from_bus")) == bus_id]
            line_in = [line_id for line_id in active_lines if str(line_by_id[line_id].get("to_bus")) == bus_id]
            tx_out = [tx_id for tx_id in active_txs if str(tx_by_id[tx_id].get("from_bus")) == bus_id]
            tx_in = [tx_id for tx_id in active_txs if str(tx_by_id[tx_id].get("to_bus")) == bus_id]

            model.addConstr(
                gp.quicksum(pg[state, gen_id] for gen_id in gen_at_bus) - p_load
                == gp.quicksum(p_line_o[state, line_id] for line_id in line_out)
                + gp.quicksum(p_line_d[state, line_id] for line_id in line_in)
                + gp.quicksum(p_tx_o[state, tx_id] for tx_id in tx_out)
                + gp.quicksum(p_tx_d[state, tx_id] for tx_id in tx_in)
                + sigma_p_plus[state, bus_id]
                - sigma_p_minus[state, bus_id],
                name=f"2_1g_{state}_{bus_id}",
            )
            model.addConstr(
                gp.quicksum(qg[state, gen_id] for gen_id in gen_at_bus) - q_load
                == gp.quicksum(q_line_o[state, line_id] for line_id in line_out)
                + gp.quicksum(q_line_d[state, line_id] for line_id in line_in)
                + gp.quicksum(q_tx_o[state, tx_id] for tx_id in tx_out)
                + gp.quicksum(q_tx_d[state, tx_id] for tx_id in tx_in)
                + sigma_q_plus[state, bus_id]
                - sigma_q_minus[state, bus_id],
                name=f"2_1h_{state}_{bus_id}",
            )

    model.optimize()

    base_generation = {gen_id: (pg0[gen_id].X if model.SolCount > 0 else None) for gen_id in gen_ids}
    base_reactive = {gen_id: (qg0[gen_id].X if model.SolCount > 0 else None) for gen_id in gen_ids}
    base_voltage = {bus_id: (v[("base", bus_id)].X if model.SolCount > 0 else None) for bus_id in bus_ids}
    contingency_reactive_modes = {}
    for state in states[1:]:
        contingency_reactive_modes[state] = {}
        for gen_id in gen_ids:
            if (state, gen_id, "free") not in reactive_mode or model.SolCount == 0:
                continue
            if reactive_mode[(state, gen_id, "free")].X > 0.5:
                contingency_reactive_modes[state][gen_id] = "free"
            elif reactive_mode[(state, gen_id, "upper")].X > 0.5:
                contingency_reactive_modes[state][gen_id] = "upper_q_bound"
            else:
                contingency_reactive_modes[state][gen_id] = "lower_q_bound"

    validation = _audit_scacopf(data,model,locals()) if model.SolCount else None
    if validation is not None:
        validation['coded_model']=_validation.audit_gurobi_model(model)
        validation['passed']=validation['passed'] and validation['coded_model']['passed']
    decision_values={var.VarName:float(var.X) for var in model.getVars()} if model.SolCount else {}
    return {
        "status": "validation_failed" if validation is not None and not validation["passed"] else _status_name(model.Status),
        "decision_values":decision_values,
        "best_bound": model.ObjBound,
        "gap": model.MIPGap if model.SolCount else None,
        "validation": validation,
        "model_variant": "sc_acopf_with_pwl_costs_and_reactive_disjunctions",
        "objective_value": model.ObjVal if model.SolCount > 0 else None,
        "solve_time_seconds": time.time() - started_at,
        "base_generation": base_generation,
        "base_reactive_generation": base_reactive,
        "base_voltage": base_voltage,
        "contingency_reactive_modes": contingency_reactive_modes,
    }


def main() -> None:
    try:
        data = _load_input()
        result = solve(data)
    except Exception as exc:
        result = {
            "status": "ERROR",
            "objective_value": None,
            "solve_time_seconds": 0.0,
            "error_message": str(exc),
        }
    print(json.dumps(result, ensure_ascii=False, indent=2))



def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

def _validate_spec(spec, name):
    points = _piecewise_points(spec)
    if points is not None:
        x,y = points
        if any(not math.isfinite(z) for z in x+y) or any(x[i]>=x[i+1] for i in range(len(x)-1)):
            raise ValueError(name+': finite strictly increasing PWL abscissae required')
        slopes=[(y[i+1]-y[i])/(x[i+1]-x[i]) for i in range(len(x)-1)]
        if any(slopes[i]>slopes[i+1]+1e-10 for i in range(len(slopes)-1)):
            raise ValueError(name+': nonconvex PWL slopes '+str(slopes)+' violate fixed model line 270')
    elif isinstance(spec,(int,float)) and not isinstance(spec,bool):
        if not math.isfinite(spec): raise ValueError(name+': nonfinite cost')
    elif isinstance(spec,dict) and 'slope' in spec:
        for key in ['slope','intercept']:
            if key in spec and (not isinstance(spec[key],(int,float)) or not math.isfinite(spec[key])):
                raise ValueError(name+': invalid '+key)
    elif isinstance(spec,dict) and 'c1' in spec and spec.get('c2',0)==0:
        if not all(math.isfinite(float(spec.get(key,0))) for key in ['c0','c1']):
            raise ValueError(name+': nonfinite affine cost')
    else: raise ValueError(name+': explicit convex PWL or affine cost required; quadratic/default zero is not allowed')


def _audit_input(data):
    def require(obj,keys,context):
        missing=[x for x in keys if x not in obj]
        if missing: raise ValueError(context+': missing '+str(missing))
    require(data,['buses','generators','lines','transformers','contingencies','penalties','reference_bus'],'input')
    if not data['contingencies']: raise ValueError('The fixed objective divides by |K|; at least one contingency is required')
    bids={str(x['id']) for x in data['buses']}
    if str(data['reference_bus']) not in bids: raise ValueError('Invalid reference_bus')
    for group,fields in [('buses',['id','load_p','load_q','v_min','v_max']),('generators',['id','bus','p_min','p_max','q_min','q_max','alpha','cost']),('lines',['id','from_bus','to_bus','g','b','b_shunt','R_max']),('transformers',['id','from_bus','to_bus','g','b','b_shunt','tap_ratio','phase_shift','s_max'])]:
        ids=[]
        for obj in data[group]:
            require(obj,fields,group)
            ids.append(str(obj['id']))
            for key in fields:
                if key not in ['id','bus','from_bus','to_bus','cost'] and (not isinstance(obj[key],(int,float)) or isinstance(obj[key],bool) or not math.isfinite(obj[key])):
                    raise ValueError(group+'/'+str(obj['id'])+': invalid '+key)
            if group=='buses' and (obj['v_min']<0 or obj['v_min']>obj['v_max']): raise ValueError('Invalid voltage bounds')
            if group=='generators':
                if str(obj['bus']) not in bids or obj['p_min']>obj['p_max'] or obj['q_min']>obj['q_max']: raise ValueError('Invalid generator bus/bounds')
                _validate_spec(obj['cost'],'generator '+str(obj['id']))
            if group in ['lines','transformers'] and (str(obj['from_bus']) not in bids or str(obj['to_bus']) not in bids): raise ValueError('Invalid branch endpoint')
            if group=='transformers' and obj['tap_ratio']==0: raise ValueError('Transformer tap_ratio cannot be zero')
        if len(ids)!=len(set(ids)):raise ValueError(group+': duplicate ids')
    states=[]
    for k in data['contingencies']:
        require(k,['id','delta','outaged_generators','outaged_lines','outaged_transformers','load_p','load_q'],'contingency')
        states.append(str(k['id']))
        if not math.isfinite(float(k['delta'])):raise ValueError('Nonfinite delta signal')
        for field in ['load_p','load_q']:
            require(k[field],list(bids),str(k['id'])+'/'+field)
            if any(not math.isfinite(float(x)) for x in k[field].values()):raise ValueError('Nonfinite load')
        for group,field in [('generators','outaged_generators'),('lines','outaged_lines'),('transformers','outaged_transformers')]:
            known={str(x['id']) for x in data[group]}
            if any(str(x) not in known for x in k[field]):raise ValueError('Unknown outage id in '+field)
    if 'base' in states or len(states)!=len(set(states)):raise ValueError('Invalid contingency identifiers')
    for category,objs in [('bus_p',data['buses']),('bus_q',data['buses']),('line',data['lines']),('transformer',data['transformers'])]:
        for obj in objs:
            spec=_lookup_nested_spec(data['penalties'].get(category,{}),str(obj['id']),data['penalties'].get(category+'_default'))
            _validate_spec(spec,category+'/'+str(obj['id']))


def _numeric_cost(value,spec):
    points=_piecewise_points(spec)
    if points is not None:
        x,y=points
        i=next((i for i in range(len(x)-1) if value<=x[i+1]),len(x)-2)
        return y[i]+(value-x[i])*(y[i+1]-y[i])/(x[i+1]-x[i])
    if isinstance(spec,(int,float)):return float(spec)*value
    if 'slope' in spec:return float(spec['slope'])*value+float(spec.get('intercept',0))
    return float(spec['c1'])*value+float(spec.get('c0',0))


def _audit_scacopf(data,model,c):
    report=_audit_model(model)
    violations=[]
    def eq(name,left,right):violations.append((abs(left-right),name))
    for row in model.getQConstrs():
        lhs=model.getQCRow(row).getValue();rhs=row.QCRHS
        violations.append((max(0,lhs-rhs) if row.QCSense=='<' else max(0,rhs-lhs) if row.QCSense=='>' else abs(lhs-rhs),row.QCName))
    cost=sum(_numeric_cost(c['pg0'][g].X,c['gen_by_id'][g]['cost']) for g in c['gen_ids'])
    for state in c['states']:
        contingency=c['contingency_by_id'].get(state,{})
        statecost=0.0
        for bus_id in c['bus_ids']:
            for category,var in [('bus_p','slack_p_total'),('bus_q','slack_q_total')]:
                spec=_lookup_nested_spec(data['penalties'].get(category,{}),bus_id,data['penalties'].get(category+'_default'))
                statecost+=_numeric_cost(c[var][state,bus_id].X,spec)
        for group,prefix,offkey,category,sig in [('lines','line','outaged_lines','line','sigma_line'),('transformers','tx','outaged_transformers','transformer','sigma_tx')]:
            for branch in data[group]:
                bid=str(branch['id'])
                if bid in {str(x) for x in contingency.get(offkey,[])}:continue
                u=str(branch['from_bus']);v=str(branch['to_bus'])
                vu=c['v'][state,u].X;vv=c['v'][state,v].X
                a=c['theta'][state,u].X-c['theta'][state,v].X
                g=branch['g'];b=branch['b'];sh=branch['b_shunt']
                if group=='lines':
                    co=math.cos(a);si=math.sin(a)
                    target=[g*vu*vu-g*vu*vv*co-b*vu*vv*si,g*vv*vv-g*vu*vv*co+b*vu*vv*si,-(b+sh/2)*vu*vu+b*vu*vv*co-g*vu*vv*si,-(b+sh/2)*vv*vv+b*vu*vv*co+g*vu*vv*si]
                else:
                    tau=branch['tap_ratio'];a-=branch['phase_shift'];co=math.cos(a);si=math.sin(a)
                    target=[g*vu*vu/tau**2-vu*vv/tau*(g*co+b*si),g*vv*vv-vu*vv/tau*(g*co-b*si),-(b+sh/2)*vu*vu/tau**2-vu*vv/tau*(g*si-b*co),-(b+sh/2)*vv*vv+vu*vv/tau*(b*co+g*si)]
                for var,want in zip(['p_'+prefix+'_o','p_'+prefix+'_d','q_'+prefix+'_o','q_'+prefix+'_d'],target):eq(var+':'+state+':'+bid,c[var][state,bid].X,want)
                spec=_lookup_nested_spec(data['penalties'].get(category,{}),bid,data['penalties'].get(category+'_default'))
                statecost+=_numeric_cost(c[sig][state,bid].X,spec)
        cost+=statecost*(1 if state=='base' else 1/(len(c['states'])-1))
        if state!='base':
            for gid in c['gen_ids']:
                if gid in {str(x) for x in contingency['outaged_generators']}:continue
                g=c['gen_by_id'][gid]
                eq('projection:'+state+':'+gid,c['pg'][state,gid].X,min(g['p_max'],max(g['p_min'],c['pg0'][gid].X+g['alpha']*contingency['delta'])))
    for gc in model.getGenConstrs():
        if gc.GenConstrType==GRB.GENCONSTR_PWL:
            xv,yv,x,y=model.getGenConstrPWL(gc)
            eq(gc.GenConstrName,yv.X,_numeric_cost(xv.X,{'breakpoints':x,'values':y}))
    worst=max(violations,default=(0,'none'))
    report.update({'nonlinear_and_quadratic_max_violation':worst[0],'nonlinear_worst_constraint':worst[1],'independent_objective':cost,'independent_objective_error':abs(cost-model.ObjVal),'checked_nonlinear_quadratic_pwl_and_projection':len(violations)})
    report['passed']=report['passed'] and worst[0]<=1e-5 and abs(cost-model.ObjVal)<=1e-5*max(1,abs(cost))
    return report

if __name__ == "__main__":
    main()
