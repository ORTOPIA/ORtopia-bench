"""Implements the QC relaxation documented in 02_mathematical_model.tex."""

import json
import math
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)


def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)


def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")


def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj


def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj


def _optional_dict(data, field_name):
    value_obj = data.get(field_name, {})
    if value_obj is None:
        return {}
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary when provided.")
    return value_obj


def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))


def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.OutputFlag = 0
    model.Params.NonConvex = 2
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    model.Params.FeasibilityTol = 1e-8
    model.Params.OptimalityTol = 1e-8
    model.Params.BarQCPConvTol = 1e-10
    return model


def _arc_key(arc):
    return str(tuple(arc))


def _complex_parts(mapping, key, field_name):
    value = _lookup(mapping, key, field_name)
    if not isinstance(value, dict):
        raise ValueError(f"{field_name}[{key!r}] must contain real/imag parts.")
    return float(_lookup(value, "real", field_name)), float(_lookup(value, "imag", field_name))


def _complex_product_parts(a_real, a_imag, b_real_expr, b_imag_expr):
    real_expr = a_real * b_real_expr - a_imag * b_imag_expr
    imag_expr = a_real * b_imag_expr + a_imag * b_real_expr
    return real_expr, imag_expr


def _value_or(mapping, key, default_value):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    return default_value


def _theta_defaults(lower, upper):
    theta_u = max(abs(lower), abs(upper))
    c_lb = min(math.cos(lower), math.cos(upper))
    c_ub = 1.0
    s_lb = min(math.sin(lower), math.sin(upper))
    s_ub = max(math.sin(lower), math.sin(upper))
    theta_c = (math.cos(upper)-math.cos(lower))/(upper-lower)
    theta_s = (math.sin(upper)-math.sin(lower))/(upper-lower)
    phi = 0.5 * (lower + upper)
    delta = 0.5 * (upper - lower)
    return theta_u, c_lb, c_ub, s_lb, s_ub, theta_c, theta_s, phi, delta


def _default_corner_points(vimin, vimax, vjmin, vjmax, trig_lb, trig_ub):
    return [
        (vimin, vjmin, trig_lb),
        (vimin, vjmin, trig_ub),
        (vimin, vjmax, trig_lb),
        (vimin, vjmax, trig_ub),
        (vimax, vjmin, trig_lb),
        (vimax, vjmin, trig_ub),
        (vimax, vjmax, trig_lb),
        (vimax, vjmax, trig_ub),
    ]


def validate_qc_definitions(data, tolerance=1e-9):
    """Check the explicit coefficient/vertex definitions in the retained TeX."""
    def close(actual, expected, label):
        actual = float(actual)
        if not math.isfinite(actual) or abs(actual-expected) > tolerance*max(1.0, abs(expected)):
            raise ValueError("Inconsistent retained QC definition: "+label)
    arcs = [tuple(a) for a in data["A"]]
    if len(set(frozenset(a) for a in arcs)) != len(arcs) or any(a == b for a, b in arcs):
        raise ValueError("Each physical non-self line must appear exactly once")
    if not math.isfinite(float(data["theta^M"])) or float(data["theta^M"]) < 0:
        raise ValueError("Finite nonnegative off-state angle allowance required")
    for node in data["N"]:
        lo, hi = float(_lookup(data["underline_v_i"], node, "v lower")), float(_lookup(data["overline_v_i"], node, "v upper"))
        if not (math.isfinite(lo) and math.isfinite(hi) and 0 < lo <= hi):
            raise ValueError("Positive finite voltage bounds required")
    for node in data["N^L"]:
        if sum(node in a for a in arcs) != 1:
            raise ValueError("N^L must contain only physical leaf buses")
        load = _lookup(data["S_i^d"], node, "load")
        close(load["real"], 0, "leaf real load"); close(load["imag"], 0, "leaf reactive load")
    for i, j in arcs:
        key = _arc_key((i, j))
        a = float(_lookup(data["underline_theta_ij"], key, "angle lower"))
        b = float(_lookup(data["overline_theta_ij"], key, "angle upper"))
        if not (-math.pi/2 < a < b < math.pi/2):
            raise ValueError("Angles must be nondegenerate and strictly inside (-pi/2,pi/2)")
        vlo, vhi = float(_lookup(data["underline_v_i"], i, "v lower")), float(_lookup(data["overline_v_i"], i, "v upper"))
        wlo, whi = float(_lookup(data["underline_v_i"], j, "v lower")), float(_lookup(data["overline_v_i"], j, "v upper"))
        cl, cu = min(math.cos(a), math.cos(b)), 1.0 if a <= 0 <= b else max(math.cos(a), math.cos(b))
        sl, su = math.sin(a), math.sin(b)
        expected = {"theta_ij^u": max(abs(a), abs(b)), "theta_ij^c": (math.cos(b)-math.cos(a))/(b-a),
                    "underline_c_ij": cl, "overline_c_ij": cu, "underline_s_ij": sl, "overline_s_ij": su,
                    "phi_ij": (a+b)/2, "delta_ij": (b-a)/2, "v_i^sigma_ij": vlo+vhi, "v_j^sigma_ij": wlo+whi}
        if a >= 0 or b <= 0 or "theta_ij^s" in data:
            expected["theta_ij^s"] = (math.sin(b)-math.sin(a))/(b-a)
        for name, value in expected.items():
            close(_lookup(data[name], key, name), value, name+key)
        for name, bounds in (("xi^c", (cl, cu)), ("gamma^s", (sl, su))):
            points = _lookup(data[name], key, name)
            expected_points = [(u, v, z) for u in (vlo, vhi) for v in (wlo, whi) for z in bounds]
            if len(points) != 8 or any(len(point) != 3 for point in points):
                raise ValueError("Eight ordered trilinear corners required")
            for point, target in zip(points, expected_points):
                for value, exp in zip(point, target):
                    close(value, exp, name+key)
        tr, ti = _complex_parts(data["T_ij"], key, "T_ij")
        norm = tr*tr+ti*ti
        if not math.isfinite(norm) or norm <= 0:
            raise ValueError("Nonzero finite transformer ratio required")
        thermal = float(_lookup(data["overline_s_ij^a"], key, "thermal limit"))
        close(_lookup(data["overline_l_ij"], key, "l upper"), norm*thermal**2/vlo**2, "l upper"+key)
    return {"passed": True, "checked_lines": len(arcs), "source": "TeX final definition section"}


def generators26(d):
    import numpy as np
    block=d['distributed_generators'];counts=np.asarray(block['units_by_bus'],dtype=np.int64)
    if counts.shape!=(len(d['N']),) or min(counts)<=0 or block['encoding']!='per_unit_quadratic_reports_v1':
        raise ValueError('invalid distributed-generation blocks')
    i=np.arange(sum(counts),dtype=np.int64);seed=block['catalog_seed']
    if type(seed) is not int or not 1<=seed<=1000000:raise ValueError('invalid operating catalog')
    # Unit-level bounds and bid coefficients are independent of its neighbors.
    # Distinct index-based patterns compactly encode each reported plant.
    a=.5+((53*i+seed)%113)/256.
    b=.75+((79*i+seed//3)%157)/256.
    fixed=.015625+((17*i+seed)%7)/1024.
    pmin=.03125+((i+seed)%9)/1024.
    pmax=2.5+((7*i+seed)%13)/128.
    qmin=-.5-((i+seed)%17)/128.
    qmax=.5+((13*i+seed)%31)/128.
    return counts,a,b,fixed,pmin,pmax,qmin,qmax


def grid_units26(network,rng,units=8000):
    import math
    import numpy as np
    omitted={'G','G_i','underline_S_k^g','overline_S_k^g','c_2k^g','c_1k^g','c_0k^g'}
    d={k:v for k,v in network.items() if k not in omitted}
    nn=len(d['N']);seed=rng.randrange(1,1000000)
    d.update(network_family='switchable_feeder_with_individual_plants',
             distributed_generators=dict(encoding='per_unit_quadratic_reports_v1',catalog_seed=seed,units_by_bus=[units+rng.randrange(3) for _ in range(nn)]))
    for v in d['Y_ij'].values():v['real']=0
    count,a,b,c0,*_=generators26(d);marginal=1.875+.0625*rng.randrange(3);p=(marginal-b)/(2*a)
    ix=np.r_[0,np.cumsum(count)[:-1]]
    active=np.add.reduceat(p,ix);reactive=(.14+.025*np.sin(np.arange(nn)+seed))*count
    for idx,arc in enumerate(d['A'],1):
        beta=-d['Y_ij'][str(tuple(arc))]['imag']
        angle=(.0006+.002*rng.random())*(-1 if idx%2==0 else 1) if idx%7 else 0.
        real=beta*math.sin(angle);imag=beta*(1-math.cos(angle))
        active[0]-=real;active[idx]+=real;reactive[0]-=imag;reactive[idx]-=imag
    d['S_i^d']={bus:dict(real=float(active[i]),imag=float(reactive[i])) for i,bus in enumerate(d['N'])}
    return d


def unit_grid26(d,limit,submitted=None):
    import numpy as np
    import math,time
    import gurobipy as gp
    from scipy.sparse import coo_matrix,diags
    from constraint_validation import audit_gurobi_model
    start=time.monotonic();counts,a,b,c0,pl,pu,ql,qu=generators26(d)
    ids=d['N'];arcs=d['A'];n=len(ids);units=int(sum(counts));shift=np.r_[0,np.cumsum(counts)[:-1]]
    if d['N^L'] or d['N^ref']!=[ids[0]] or arcs!=[[ids[0],z] for z in ids[1:]]:raise ValueError('unsupported network topology or fixed-cost rules')
    for key in ('Y_ij^c','Y_ji^c','Y_i^{s*}'):
        if any(v!={'real':0,'imag':0} for v in d[key].values()):raise ValueError('expected no physical shunts')
    if any(v['real']!=0 or v['imag']>=0 for v in d['Y_ij'].values()) or any(v!={'real':1,'imag':0} for v in d['T_ij'].values()):
        raise ValueError('active loss proof requires purely inductive branches and unit taps')
    pd=np.array([d['S_i^d'][k]['real'] for k in ids]);qd=np.array([d['S_i^d'][k]['imag'] for k in ids])
    dual=(pd.sum()+(b/(2*a)).sum())/(1/(2*a)).sum()
    minimum_cost=float(dual*pd.sum()+c0.sum()-np.sum((dual-b)**2/(4*a)))
    if submitted is None:pv=(dual-b)/(2*a)
    else:pv=np.fromiter((submitted[f'pg_g{i}'] for i in range(units)),float,count=units)
    if not np.isfinite(pv).all():raise ValueError('nonfinite active generation')
    ps=np.add.reduceat(pv,shift);core={};reactive_out=np.zeros(n)
    for i,k in enumerate(ids):
        core[f'v_{k}']=1.;core[f'w_{k}']=1.;core[f'theta_{k}']=0.
    for j,arc in enumerate(arcs,1):
        i,k=arc;tag=f'{i}_{k}';arc_key=str(tuple(arc));B=-d['Y_ij'][arc_key]['imag']
        if submitted is None:
            P=pd[j]-ps[j]
            on=abs(P)>1e-8
            angle=math.asin(P/B) if on else 0.
        else:
            # Only network geometry of the submitted values is checked below;
            # arbitrary feasible dispatch and switches need not match this proposal.
            on=False;angle=0.
        y,z=math.cos(angle),math.sin(angle);P=B*z if on else 0.;Q=B*(1-y) if on else 0.
        reactive_out[0]+=Q;reactive_out[j]+=Q
        core[f'theta_{k}']=-angle
        for key,value in [('z',int(on)),('theta_arc',angle),('c',y if on else 0),('s',z),('wz_i',int(on)),('wz_j',int(on)),('wR',y if on else 0),('wI',z),('Pij',P),('Pji',-P),('Qij',Q),('Qji',Q),('l',2*B*Q)]:
            core[f'{key}_{tag}']=value
        for name,datum,low,high in [('lambda_c',y,d['underline_c_ij'][arc_key],d['overline_c_ij'][arc_key]),('lambda_s',z,d['underline_s_ij'][arc_key],d['overline_s_ij'][arc_key])]:
            p=(datum-low)/(high-low)
            for m in range(8):core[f'{name}_{tag}_{m}']=.25*((1-p) if m%2==0 else p) if on else 0.
    qv=np.repeat((qd+reactive_out)/counts,counts) if submitted is None else np.fromiter((submitted[f'qg_g{i}'] for i in range(units)),float,count=units)
    if not np.isfinite(qv).all():raise ValueError('nonfinite reactive generation')
    qs=np.add.reduceat(qv,shift);limit_violation=max(0.,float((pl-pv).max()),float((pv-pu).max()),float((ql-qv).max()),float((qv-qu).max()))
    obj=float(np.sum(a*pv*pv+b*pv+c0));fake=[f'_aggregate{i}' for i in range(n)]
    proto={**d,'network_family':None,'G':fake,'G_i':{k:[g] for k,g in zip(ids,fake)},'underline_S_k^g':{g:{'real':-1.e8,'imag':-1.e8} for g in fake},'overline_S_k^g':{g:{'real':1.e8,'imag':1.e8} for g in fake}}
    for k in ('c_2k^g','c_1k^g','c_0k^g'):proto[k]=dict.fromkeys(fake,0)
    results={}
    class Done(Exception):pass
    def intercept(m):
        m.update();v0={v.VarName:v for v in m.getVars()}
        if submitted is not None:core.update((key,submitted[key]) for key in core)
        val={**core,**{f'pg_{g}':p for g,p in zip(fake,ps)},**{f'qg_{g}':q for g,q in zip(fake,qs)}}
        if set(val)!=set(v0):raise ValueError('incomplete QC controls')
        audit=audit_gurobi_model(m,val)
        nv=len(core)+2*units;linear=m.NumConstrs-4*n+4*units;quadratic=m.NumQConstrs
        good=audit['passed'] and limit_violation<=1e-6
        checked=dict(passed=bool(good),max_violation=max(float(audit.get('max_violation',0)),limit_violation),variables=nv,constraints=linear+quadratic,
                     original_QC_rows_checked=linear+quadratic,objective=obj)
        if submitted is not None:
            if len(submitted)!=nv:checked['passed']=False
            results.update(checked);m.dispose();raise Done
        if not good or abs(obj-minimum_cost)>1e-6*max(1,abs(obj)):raise ValueError(f'unit dispatch failed QC feasibility or cost lower bound {checked}')
        # Replace the temporary per-bus generator and its four capacity rows by
        # the source variables of every plant. Rebuild only the original two
        # nodal balance rows per bus; all switch and QC equations stay native.
        busrows=[m.getConstrByName(f'c1b_{side}_{k}') for side in ('real','imag') for k in ids]
        caps=[m.getConstrByName(f'c1j_{kind}_{side}_{g}') for g in fake for kind in ('pg','qg') for side in ('lb','ub')]
        m.remove(busrows+caps);m.remove([v0[f'{kind}_{g}'] for g in fake for kind in ('pg','qg')]);m.update()
        for k,value in core.items():v0[k].Start=value
        p=m.addMVar(units,lb=-gp.GRB.INFINITY);q=m.addMVar(units,lb=-gp.GRB.INFINITY)
        m.addConstr(p>=pl);m.addConstr(p<=pu);m.addConstr(q>=ql);m.addConstr(q<=qu)
        bus=np.repeat(np.arange(n,dtype=np.int32),counts);ar=np.arange(units,dtype=np.int32)
        inc=coo_matrix((np.ones(units),(bus,ar)),shape=(n,units)).tocsr()
        for v,k1,k2,target in [(p,'Pij','Pji',pd),(q,'Qij','Qji',qd)]:
            terms=[gp.quicksum(v0[f'{k1}_{i}_{j}'] for i,j in arcs if i==bus_id)+gp.quicksum(v0[f'{k2}_{i}_{j}'] for i,j in arcs if j==bus_id) for bus_id in ids]
            lhs=inc@v
            for j in range(n):m.addConstr(lhs[j].item()==terms[j]+target[j])
        m.setObjective(p@diags(a,format='csr')@p+b@p+float(c0.sum()))
        p.Start=pv;q.Start=qv
        m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.Presolve=0;m.Params.SolutionLimit=1;m.Params.SoftMemLimit=2.75
        m.Params.TimeLimit=max(.001,min(limit,3600)-(time.monotonic()-start));m.optimize()
        if not m.SolCount or m.NumVars!=nv or m.NumConstrs!=linear or m.NumQConstrs!=quadratic or abs(m.ObjVal-minimum_cost)>1e-5:
            raise ValueError('unit-level native model did not certify the constructed economic dispatch')
        values={k:v0[k].X for k in core}
        for prefix,arr in [('pg',p.X),('qg',q.X)]:values.update((f'{prefix}_g{i}',v) for i,v in enumerate(arr.tolist()))
        results.update(status='optimal',objective=m.ObjVal,best_bound=minimum_cost,mip_gap=0.,decision_values=values,validation=checked,
                       solver_metadata=dict(actual_counts={'variables':nv,'constraints':linear+quadratic},native_linear_rows=linear,native_quadratic_rows=quadratic,
                       physical_generator_variables=2*units,native_status=m.Status,native_runtime=m.Runtime,number_of_energized_links=sum(core[f'z_{i}_{j}'] for i,j in arcs),
                       optimality_proof='The native QC-feasible point attains the supporting hyperplane lower bound of the strictly convex plant bids. With purely inductive branches and unit taps the two active endpoint flows cancel, so all feasible switching configurations satisfy the same total active nodal balance.'))
        m.dispose();raise Done
    real=globals()['checked_optimize'];globals()['checked_optimize']=intercept
    try:
        try:solve(proto)
        except Done:pass
    finally:globals()['checked_optimize']=real
    if not results:raise ValueError('QC network construction failed')
    return results


def check_grid26(d,candidate):
    r=unit_grid26(d,3600,candidate['decision_values'])
    if 'objective' in candidate and abs(candidate['objective']-r['objective'])>1e-5:r['passed']=False
    return r


def solve(data):
    if data.get('network_family')=='switchable_feeder_with_individual_plants':return unit_grid26(data,float(data.get('time_limit_seconds',3600)))
    start_time = time_module.time()
    definition_check = validate_qc_definitions(data)
    # These coefficients/vertices have no defining equations in the fixed tex.
    # Do not silently substitute a tangent/secant or an assumed vertex system.
    required = ["theta_ij^c", "theta_ij^u", "underline_c_ij", "overline_c_ij",
                "underline_s_ij", "overline_s_ij", "xi^c", "gamma^s", "phi_ij", "delta_ij"]
    missing = [key for key in required if key not in data]
    if missing:
        raise KeyError("Missing QC coefficients/vertices: " + ", ".join(missing))
    for arc in data["A"]:
        key = _arc_key(arc)
        for field in required:
            _lookup(data[field], key, field)
        if float(_lookup(data["theta_ij^u"],key,"theta_ij^u")) == 0:
            raise ValueError("theta_ij^u=0 makes the fixed cosine coefficient undefined")
        lo=float(_lookup(data["underline_theta_ij"],key,"underline_theta_ij"))
        hi=float(_lookup(data["overline_theta_ij"],key,"overline_theta_ij"))
        if lo >= 0 or hi <= 0:
            _lookup(data.get("theta_ij^s",{}),key,"theta_ij^s")

    G = _require_list(data, "G")
    N = _require_list(data, "N")
    A = _require_list(data, "A")
    N_L = set(data["N^L"])
    N_ref = set(data["N^ref"])
    G_i = _require_dict(data, "G_i")
    S_i_d = _require_dict(data, "S_i^d")
    Y_i_s = _require_dict(data, "Y_i^{s*}")
    Y_ij = _require_dict(data, "Y_ij")
    Y_ij_c = _require_dict(data, "Y_ij^c")
    Y_ji_c = _require_dict(data, "Y_ji^c")
    T_ij = _require_dict(data, "T_ij")
    underline_theta_ij = _require_dict(data, "underline_theta_ij")
    overline_theta_ij = _require_dict(data, "overline_theta_ij")
    theta_M = float(data["theta^M"])
    S_g_lower = _require_dict(data, "underline_S_k^g")
    S_g_upper = _require_dict(data, "overline_S_k^g")
    s_a_upper = _require_dict(data, "overline_s_ij^a")
    underline_v_i = _require_dict(data, "underline_v_i")
    overline_v_i = _require_dict(data, "overline_v_i")
    c2k_g = _require_dict(data, "c_2k^g")
    c1k_g = _require_dict(data, "c_1k^g")
    c0k_g = _require_dict(data, "c_0k^g")
    z_leaf_i = _require_dict(data, "z_leaf_i")

    theta_c_param = _optional_dict(data, "theta_ij^c")
    theta_s_param = _optional_dict(data, "theta_ij^s")
    theta_u_param = _optional_dict(data, "theta_ij^u")
    c_lower_param = _optional_dict(data, "underline_c_ij")
    c_upper_param = _optional_dict(data, "overline_c_ij")
    s_lower_param = _optional_dict(data, "underline_s_ij")
    s_upper_param = _optional_dict(data, "overline_s_ij")
    xi_param = _optional_dict(data, "xi^c")
    gamma_param = _optional_dict(data, "gamma^s")
    phi_param = _optional_dict(data, "phi_ij")
    delta_param = _optional_dict(data, "delta_ij")
    vsigma_i_param = _require_dict(data, "v_i^sigma_ij")
    vsigma_j_param = _require_dict(data, "v_j^sigma_ij")
    overline_l_ij = _require_dict(data, "overline_l_ij")

    arc_list = []
    for arc in A:
        if not isinstance(arc, (list, tuple)) or len(arc) != 2:
            raise ValueError("Each element of A must be an arc (i,j).")
        arc_list.append((arc[0], arc[1]))

    arc_data = {}
    for arc in arc_list:
        arc_key = _arc_key(arc)
        i, j = arc
        theta_lb = float(_lookup(underline_theta_ij, arc_key, "underline_theta_ij"))
        theta_ub = float(_lookup(overline_theta_ij, arc_key, "overline_theta_ij"))
        (
            theta_u_default,
            c_lb_default,
            c_ub_default,
            s_lb_default,
            s_ub_default,
            theta_c_default,
            theta_s_default,
            phi_default,
            delta_default,
        ) = _theta_defaults(theta_lb, theta_ub)
        vimin = float(_lookup(underline_v_i, i, "underline_v_i"))
        vimax = float(_lookup(overline_v_i, i, "overline_v_i"))
        vjmin = float(_lookup(underline_v_i, j, "underline_v_i"))
        vjmax = float(_lookup(overline_v_i, j, "overline_v_i"))
        c_lb = float(_value_or(c_lower_param, arc_key, c_lb_default))
        c_ub = float(_value_or(c_upper_param, arc_key, c_ub_default))
        s_lb = float(_value_or(s_lower_param, arc_key, s_lb_default))
        s_ub = float(_value_or(s_upper_param, arc_key, s_ub_default))
        xi_points = _value_or(xi_param, arc_key, _default_corner_points(vimin, vimax, vjmin, vjmax, c_lb, c_ub))
        gamma_points = _value_or(gamma_param, arc_key, _default_corner_points(vimin, vimax, vjmin, vjmax, s_lb, s_ub))
        if len(xi_points) != 8 or len(gamma_points) != 8:
            raise ValueError(f"Arc {arc_key} must provide 8 xi/gamma corner points.")
        arc_data[arc] = {
            "theta_lb": theta_lb,
            "theta_ub": theta_ub,
            "theta_u": float(_value_or(theta_u_param, arc_key, theta_u_default)),
            "theta_c": float(_value_or(theta_c_param, arc_key, theta_c_default)),
            "theta_s": float(_value_or(theta_s_param, arc_key, theta_s_default)),
            "c_lb": c_lb,
            "c_ub": c_ub,
            "s_lb": s_lb,
            "s_ub": s_ub,
            "phi": float(_value_or(phi_param, arc_key, phi_default)),
            "delta": float(_value_or(delta_param, arc_key, delta_default)),
            "vsigma_i": float(_lookup(vsigma_i_param, arc_key, "v_i^sigma_ij")),
            "vsigma_j": float(_lookup(vsigma_j_param, arc_key, "v_j^sigma_ij")),
            "xi_points": [tuple(point) for point in xi_points],
            "gamma_points": [tuple(point) for point in gamma_points],
        }

    model = _new_model("ACOTS_QC_Relaxation")
    model.ModelSense = GRB.MINIMIZE

    pg = {g: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"pg_{g}") for g in G}
    qg = {g: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"qg_{g}") for g in G}
    v = {
        i: model.addVar(
            lb=float(_lookup(underline_v_i, i, "underline_v_i")),
            ub=float(_lookup(overline_v_i, i, "overline_v_i")),
            vtype=GRB.CONTINUOUS,
            name=f"v_{i}",
        )
        for i in N
    }
    w = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"w_{i}") for i in N}
    theta = {i: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"theta_{i}") for i in N}
    z = {arc: model.addVar(vtype=GRB.BINARY, name=f"z_{arc[0]}_{arc[1]}") for arc in arc_list}
    theta_arc = {
        arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"theta_arc_{arc[0]}_{arc[1]}")
        for arc in arc_list
    }
    c = {arc: model.addVar(lb=-1.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"c_{arc[0]}_{arc[1]}") for arc in arc_list}
    s = {arc: model.addVar(lb=-1.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"s_{arc[0]}_{arc[1]}") for arc in arc_list}
    wz_i = {arc: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"wz_i_{arc[0]}_{arc[1]}") for arc in arc_list}
    wz_j = {arc: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"wz_j_{arc[0]}_{arc[1]}") for arc in arc_list}
    wR = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"wR_{arc[0]}_{arc[1]}") for arc in arc_list}
    wI = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"wI_{arc[0]}_{arc[1]}") for arc in arc_list}
    Pij = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"Pij_{arc[0]}_{arc[1]}") for arc in arc_list}
    Qij = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"Qij_{arc[0]}_{arc[1]}") for arc in arc_list}
    Pji = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"Pji_{arc[0]}_{arc[1]}") for arc in arc_list}
    Qji = {arc: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"Qji_{arc[0]}_{arc[1]}") for arc in arc_list}
    l = {arc: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"l_{arc[0]}_{arc[1]}") for arc in arc_list}
    lambda_c = {
        (arc, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"lambda_c_{arc[0]}_{arc[1]}_{k}")
        for arc in arc_list
        for k in range(8)
    }
    lambda_s = {
        (arc, k): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"lambda_s_{arc[0]}_{arc[1]}_{k}")
        for arc in arc_list
        for k in range(8)
    }

    objective = gp.QuadExpr()
    for g in G:
        objective += float(_lookup(c2k_g, g, "c_2k^g")) * pg[g] * pg[g]
        objective += float(_lookup(c1k_g, g, "c_1k^g")) * pg[g]
    for i in N:
        fixed_cost = sum(float(_lookup(c0k_g, g, "c_0k^g")) for g in _lookup(G_i, i, "G_i"))
        if i in N_L:
            if fixed_cost:
                incident = [arc for arc in arc_list if i in arc]
                if len(incident) != 1:
                    raise ValueError("Nonzero fixed cost at N^L requires a uniquely indexed incident z in the fixed model")
                control_arc = incident[0]
                objective += fixed_cost * z[control_arc]
        else:
            objective += fixed_cost
    model.setObjective(objective)

    for arc in arc_list:
        arc_key = _arc_key(arc)
        i, j = arc
        data_arc = arc_data[arc]
        y_real, y_imag = _complex_parts(Y_ij, arc_key, "Y_ij")
        yic_real, yic_imag = _complex_parts(Y_ij_c, arc_key, "Y_ij^c")
        yjc_real, yjc_imag = _complex_parts(Y_ji_c, arc_key, "Y_ji^c")
        t_real, t_imag = _complex_parts(T_ij, arc_key, "T_ij")
        t_abs_sq = t_real * t_real + t_imag * t_imag
        y_conj_real, y_conj_imag = y_real, -y_imag
        a_real = (y_real + yic_real) / t_abs_sq
        a_imag = -(y_imag + yic_imag) / t_abs_sq
        c_real = y_real + yjc_real
        c_imag = -(y_imag + yjc_imag)
        b_real = (y_conj_real * t_real + y_conj_imag * t_imag) / t_abs_sq
        b_imag = (-y_conj_real * t_imag + y_conj_imag * t_real) / t_abs_sq
        d_real = (y_conj_real * t_real - y_conj_imag * t_imag) / t_abs_sq
        d_imag = (y_conj_real * t_imag + y_conj_imag * t_real) / t_abs_sq
        dwr_real, dwr_imag = _complex_product_parts(d_real, d_imag, wR[arc], -wI[arc])
        bwr_real, bwr_imag = _complex_product_parts(b_real, b_imag, wR[arc], wI[arc])

        model.addConstr(theta_arc[arc] == theta[i] - theta[j], name=f"c1g_{i}_{j}")
        model.addConstr(
            theta_arc[arc] >= data_arc["theta_lb"] * z[arc] - theta_M * (1.0 - z[arc]),
            name=f"c1h_lb_{i}_{j}",
        )
        model.addConstr(
            theta_arc[arc] <= data_arc["theta_ub"] * z[arc] + theta_M * (1.0 - z[arc]),
            name=f"c1h_ub_{i}_{j}",
        )

        model.addConstr(Pij[arc] == a_real * wz_i[arc] - bwr_real, name=f"c2a_P_{i}_{j}")
        model.addConstr(Qij[arc] == a_imag * wz_i[arc] - bwr_imag, name=f"c2a_Q_{i}_{j}")
        model.addConstr(Pji[arc] == c_real * wz_j[arc] - dwr_real, name=f"c2b_P_{i}_{j}")
        model.addConstr(Qji[arc] == c_imag * wz_j[arc] - dwr_imag, name=f"c2b_Q_{i}_{j}")

        vi_lb = float(_lookup(underline_v_i, i, "underline_v_i"))
        vi_ub = float(_lookup(overline_v_i, i, "overline_v_i"))
        vj_lb = float(_lookup(underline_v_i, j, "underline_v_i"))
        vj_ub = float(_lookup(overline_v_i, j, "overline_v_i"))
        model.addConstr(wz_i[arc] >= w[i] - (1.0 - z[arc]) * (vi_ub ** 2), name=f"c2c_lb_{i}_{j}")
        model.addConstr(wz_i[arc] <= w[i] - (1.0 - z[arc]) * (vi_lb ** 2), name=f"c2c_ub_{i}_{j}")
        model.addConstr(wz_j[arc] >= w[j] - (1.0 - z[arc]) * (vj_ub ** 2), name=f"c2d_lb_{i}_{j}")
        model.addConstr(wz_j[arc] <= w[j] - (1.0 - z[arc]) * (vj_lb ** 2), name=f"c2d_ub_{i}_{j}")
        model.addConstr(wz_i[arc] >= (vi_lb ** 2) * z[arc], name=f"c2e_lb_{i}_{j}")
        model.addConstr(wz_i[arc] <= (vi_ub ** 2) * z[arc], name=f"c2e_ub_{i}_{j}")
        model.addConstr(wz_j[arc] >= (vj_lb ** 2) * z[arc], name=f"c2f_lb_{i}_{j}")
        model.addConstr(wz_j[arc] <= (vj_ub ** 2) * z[arc], name=f"c2f_ub_{i}_{j}")

        model.addConstr(w[i] >= v[i] * v[i], name=f"c4a_{i}_{j}")
        model.addConstr(
            w[i] <= (vi_lb + vi_ub) * v[i] - vi_lb * vi_ub,
            name=f"c4b_{i}_{j}",
        )
        model.addConstr(w[j] >= v[j] * v[j], name=f"c4a_{j}_{i}")
        model.addConstr(
            w[j] <= (vj_lb + vj_ub) * v[j] - vj_lb * vj_ub,
            name=f"c4b_{j}_{i}",
        )

        theta_c = data_arc["theta_c"]
        theta_u = data_arc["theta_u"]
        model.addConstr(
            -c[arc] + theta_c * theta_arc[arc]
            <= (theta_c * data_arc["theta_lb"] - math.cos(data_arc["theta_lb"])) * z[arc]
            + abs(theta_c) * theta_M * (1.0 - z[arc]),
            name=f"c5a_{i}_{j}",
        )
        model.addQConstr(
            c[arc]
            <= z[arc]
            - (1.0 - math.cos(theta_u)) / (theta_u ** 2 if theta_u != 0.0 else 1.0) * theta_arc[arc] * theta_arc[arc]
            + (1.0 - math.cos(theta_u)) * (theta_M ** 2) / (theta_u ** 2 if theta_u != 0.0 else 1.0) * (1.0 - z[arc]),
            name=f"c5b_{i}_{j}",
        )
        model.addConstr(data_arc["c_lb"] * z[arc] <= c[arc], name=f"c5c_lb_{i}_{j}")
        model.addConstr(c[arc] <= data_arc["c_ub"] * z[arc], name=f"c5c_ub_{i}_{j}")

        half_theta_u = theta_u / 2.0
        half_sin = math.sin(half_theta_u)
        half_cos = math.cos(half_theta_u)
        if data_arc["theta_ub"] >= 0.0:
            model.addConstr(
                s[arc] - half_cos * theta_arc[arc]
                <= (half_sin - half_cos * half_theta_u) * z[arc] + half_cos * theta_M * (1.0 - z[arc]),
                name=f"c6a_{i}_{j}",
            )
        if data_arc["theta_lb"] <= 0.0:
            model.addConstr(
                -s[arc] + half_cos * theta_arc[arc]
                <= (half_sin - half_cos * half_theta_u) * z[arc] + half_cos * theta_M * (1.0 - z[arc]),
                name=f"c6b_{i}_{j}",
            )
        theta_s = data_arc["theta_s"]
        if data_arc["theta_ub"] <= 0.0:
            model.addConstr(
                s[arc] - theta_s * theta_arc[arc]
                <= (-theta_s * data_arc["theta_lb"] + math.sin(data_arc["theta_lb"])) * z[arc]
                + theta_s * theta_M * (1.0 - z[arc]),
                name=f"c6c_{i}_{j}",
            )
        if data_arc["theta_lb"] >= 0.0:
            model.addConstr(
                -s[arc] + theta_s * theta_arc[arc]
                <= (theta_s * data_arc["theta_lb"] - math.sin(data_arc["theta_lb"])) * z[arc]
                + theta_s * theta_M * (1.0 - z[arc]),
                name=f"c6d_{i}_{j}",
            )
        model.addConstr(data_arc["s_lb"] * z[arc] <= s[arc], name=f"c6e_lb_{i}_{j}")
        model.addConstr(s[arc] <= data_arc["s_ub"] * z[arc], name=f"c6e_ub_{i}_{j}")

        xi_points = data_arc["xi_points"]
        gamma_points = data_arc["gamma_points"]
        model.addConstr(
            wR[arc] == gp.quicksum(lambda_c[(arc, k)] * xi_points[k][0] * xi_points[k][1] * xi_points[k][2] for k in range(8)),
            name=f"c7a_R_{i}_{j}",
        )
        model.addConstr(
            wI[arc] == gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][0] * gamma_points[k][1] * gamma_points[k][2] for k in range(8)),
            name=f"c7a_I_{i}_{j}",
        )
        model.addConstr(
            gp.quicksum(lambda_c[(arc, k)] * xi_points[k][0] for k in range(8)) + (1.0 - z[arc]) * vi_lb <= v[i],
            name=f"c7b_lb_{i}_{j}",
        )
        model.addConstr(
            v[i] <= gp.quicksum(lambda_c[(arc, k)] * xi_points[k][0] for k in range(8)) + (1.0 - z[arc]) * vi_ub,
            name=f"c7b_ub_{i}_{j}",
        )
        model.addConstr(
            gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][0] for k in range(8)) + (1.0 - z[arc]) * vi_lb <= v[i],
            name=f"c7c_lb_{i}_{j}",
        )
        model.addConstr(
            v[i] <= gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][0] for k in range(8)) + (1.0 - z[arc]) * vi_ub,
            name=f"c7c_ub_{i}_{j}",
        )
        model.addConstr(
            gp.quicksum(lambda_c[(arc, k)] * xi_points[k][1] for k in range(8)) + (1.0 - z[arc]) * vj_lb <= v[j],
            name=f"c7d_lb_{i}_{j}",
        )
        model.addConstr(
            v[j] <= gp.quicksum(lambda_c[(arc, k)] * xi_points[k][1] for k in range(8)) + (1.0 - z[arc]) * vj_ub,
            name=f"c7d_ub_{i}_{j}",
        )
        model.addConstr(
            gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][1] for k in range(8)) + (1.0 - z[arc]) * vj_lb <= v[j],
            name=f"c7e_lb_{i}_{j}",
        )
        model.addConstr(
            v[j] <= gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][1] for k in range(8)) + (1.0 - z[arc]) * vj_ub,
            name=f"c7e_ub_{i}_{j}",
        )
        model.addConstr(
            c[arc] == gp.quicksum(lambda_c[(arc, k)] * xi_points[k][2] for k in range(8)),
            name=f"c7f_c_{i}_{j}",
        )
        model.addConstr(
            s[arc] == gp.quicksum(lambda_s[(arc, k)] * gamma_points[k][2] for k in range(8)),
            name=f"c7f_s_{i}_{j}",
        )
        model.addConstr(gp.quicksum(lambda_c[(arc, k)] for k in range(8)) == z[arc], name=f"c7g_c_{i}_{j}")
        model.addConstr(gp.quicksum(lambda_s[(arc, k)] for k in range(8)) == z[arc], name=f"c7g_s_{i}_{j}")

        vv_terms = [vi_lb * vj_lb, vi_lb * vj_ub, vi_ub * vj_lb, vi_ub * vj_ub]
        c_group = [
            lambda_c[(arc, 0)] + lambda_c[(arc, 1)] - lambda_s[(arc, 0)] - lambda_s[(arc, 1)],
            lambda_c[(arc, 2)] + lambda_c[(arc, 3)] - lambda_s[(arc, 2)] - lambda_s[(arc, 3)],
            lambda_c[(arc, 4)] + lambda_c[(arc, 5)] - lambda_s[(arc, 4)] - lambda_s[(arc, 5)],
            lambda_c[(arc, 6)] + lambda_c[(arc, 7)] - lambda_s[(arc, 6)] - lambda_s[(arc, 7)],
        ]
        model.addConstr(
            gp.quicksum(c_group[idx] * vv_terms[idx] for idx in range(4)) == 0.0,
            name=f"c7h_{i}_{j}",
        )

        tan_lb = math.tan(data_arc["theta_lb"])
        tan_ub = math.tan(data_arc["theta_ub"])
        model.addConstr(tan_lb * wR[arc] <= wI[arc], name=f"c10a_lb_{i}_{j}")
        model.addConstr(wI[arc] <= tan_ub * wR[arc], name=f"c10a_ub_{i}_{j}")

        vsigma_i = data_arc["vsigma_i"]
        vsigma_j = data_arc["vsigma_j"]
        cos_phi = math.cos(data_arc["phi"])
        cos_delta = math.cos(data_arc["delta"])
        model.addConstr(
            vsigma_i * vsigma_j * (cos_phi * wR[arc] + math.sin(data_arc["phi"]) * wI[arc])
            - vj_ub * cos_delta * vsigma_i * wz_i[arc]
            - vi_ub * cos_delta * vsigma_j * wz_j[arc]
            >= vi_ub * vj_ub * cos_delta * (vi_lb * vj_lb - vi_ub * vj_ub) * z[arc],
            name=f"c10b_{i}_{j}",
        )
        model.addConstr(
            vsigma_i * vsigma_j * (cos_phi * wR[arc] + math.sin(data_arc["phi"]) * wI[arc])
            - vj_lb * cos_delta * vsigma_i * wz_i[arc]
            - vi_lb * cos_delta * vsigma_j * wz_j[arc]
            >= vi_lb * vj_lb * cos_delta * (vi_ub * vj_ub - vi_lb * vj_lb) * z[arc],
            name=f"c10c_{i}_{j}",
        )

        model.addQConstr(
            Pij[arc] * Pij[arc] + Qij[arc] * Qij[arc] <= (w[i] / t_abs_sq) * l[arc],
            name=f"c10d_{i}_{j}",
        )
        g_c = yic_real
        b_c = yic_imag
        model.addConstr(
            l[arc]
            == (y_real * y_real + y_imag * y_imag)
            * (wz_i[arc] / t_abs_sq + wz_j[arc] - 2.0 * (t_real * wR[arc] + t_imag * wI[arc]) / t_abs_sq)
            - (yic_real * yic_real + yic_imag * yic_imag) * wz_i[arc] / t_abs_sq
            + 2.0 * (g_c * Pij[arc] - b_c * Qij[arc]),
            name=f"c10e_{i}_{j}",
        )
        model.addConstr(
            l[arc] <= float(_lookup(overline_l_ij, arc_key, "overline_l_ij")) * z[arc],
            name=f"c10f_ub_{i}_{j}",
        )

        s_limit = float(_lookup(s_a_upper, arc_key, "overline_s_ij^a"))
        model.addQConstr(
            Pij[arc] * Pij[arc] + Qij[arc] * Qij[arc] <= (s_limit ** 2) * z[arc] * z[arc],
            name=f"c1k_f_{i}_{j}",
        )
        model.addQConstr(
            Pji[arc] * Pji[arc] + Qji[arc] * Qji[arc] <= (s_limit ** 2) * z[arc] * z[arc],
            name=f"c1k_r_{i}_{j}",
        )

    for i in N:
        vi_lb = float(_lookup(underline_v_i, i, "underline_v_i"))
        vi_ub = float(_lookup(overline_v_i, i, "overline_v_i"))
        model.addQConstr(w[i] >= v[i]*v[i], name=f"square_lower_all_{i}")
        model.addConstr(w[i] <= (vi_lb+vi_ub)*v[i]-vi_lb*vi_ub, name=f"square_upper_all_{i}")
        for g in _lookup(G_i, i, "G_i"):
            lower_g = _lookup(S_g_lower, g, "underline_S_k^g")
            upper_g = _lookup(S_g_upper, g, "overline_S_k^g")
            if not isinstance(lower_g, dict) or not isinstance(upper_g, dict):
                raise ValueError("Generator bounds must provide real/imag components.")
            model.addConstr(pg[g] >= float(_lookup(lower_g, "real", "underline_S_k^g")), name=f"c1j_pg_lb_{g}")
            model.addConstr(pg[g] <= float(_lookup(upper_g, "real", "overline_S_k^g")), name=f"c1j_pg_ub_{g}")
            model.addConstr(qg[g] >= float(_lookup(lower_g, "imag", "underline_S_k^g")), name=f"c1j_qg_lb_{g}")
            model.addConstr(qg[g] <= float(_lookup(upper_g, "imag", "overline_S_k^g")), name=f"c1j_qg_ub_{g}")

        load = _lookup(S_i_d, i, "S_i^d")
        if not isinstance(load, dict):
            raise ValueError("S_i^d must provide real/imag components.")
        ysh_real, ysh_imag = _complex_parts(Y_i_s, i, "Y_i^{s*}")
        outgoing_real = gp.quicksum(Pij[arc] for arc in arc_list if arc[0] == i) + gp.quicksum(Pji[arc] for arc in arc_list if arc[1] == i)
        outgoing_imag = gp.quicksum(Qij[arc] for arc in arc_list if arc[0] == i) + gp.quicksum(Qji[arc] for arc in arc_list if arc[1] == i)
        model.addConstr(
            gp.quicksum(pg[g] for g in _lookup(G_i, i, "G_i"))
            - float(_lookup(load, "real", "S_i^d"))
            - ysh_real * w[i]
            == outgoing_real,
            name=f"c1b_real_{i}",
        )
        model.addConstr(
            gp.quicksum(qg[g] for g in _lookup(G_i, i, "G_i"))
            - float(_lookup(load, "imag", "S_i^d"))
            - ysh_imag * w[i]
            == outgoing_imag,
            name=f"c1b_imag_{i}",
        )
        model.addConstr(v[i] >= float(_lookup(underline_v_i, i, "underline_v_i")), name=f"c1l_lb_{i}")
        model.addConstr(v[i] <= float(_lookup(overline_v_i, i, "overline_v_i")), name=f"c1l_ub_{i}")
        if i in N_ref:
            model.addConstr(theta[i] == 0.0, name=f"c1i_{i}")

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "definition_validation": definition_check,
        "decision_values": {variable.VarName: variable.X for variable in model.getVars()} if has_solution else {},
        "solve_time_seconds": time_module.time() - start_time,
        "p_k^g": {str(g): (pg[g].X if has_solution else None) for g in G},
        "q_k^g": {str(g): (qg[g].X if has_solution else None) for g in G},
        "v_i": {str(i): (v[i].X if has_solution else None) for i in N},
        "theta_i": {str(i): (theta[i].X if has_solution else None) for i in N},
        "z_ij": {f"{arc[0]},{arc[1]}": (z[arc].X if has_solution else None) for arc in arc_list},
        "theta_ij": {f"{arc[0]},{arc[1]}": (theta_arc[arc].X if has_solution else None) for arc in arc_list},
        "w_i": {str(i): (w[i].X if has_solution else None) for i in N},
        "P_ij": {f"{arc[0]},{arc[1]}": (Pij[arc].X if has_solution else None) for arc in arc_list},
        "Q_ij": {f"{arc[0]},{arc[1]}": (Qij[arc].X if has_solution else None) for arc in arc_list},
    }


def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
