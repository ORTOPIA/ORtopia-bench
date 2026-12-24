from __future__ import annotations
def _reference_tune(model):
    model.Params.MIPGap = 0
    model.Params.MIPGapAbs = 0
    model.Params.NodefileStart = .25
    model.Params.Method = 1
    model.Params.Cuts = 1

def _reference_search(model, callback, deadline, gp):
    """Continue the same complete MILP with lower-memory settings after an early stop."""
    import time
    import numpy as np

    stages = []
    best = None
    best_bound = None
    while time.monotonic() < deadline:
        started = time.monotonic()
        assigned = max(0.0, deadline - started)
        model.Params.TimeLimit = assigned
        model.optimize(callback)
        finished = time.monotonic()
        stages.append(dict(status=int(model.Status), started_monotonic=started,
                           completed_monotonic=finished, time_limit_seconds=assigned,
                           native_seconds=float(model.Runtime), nodes=float(model.NodeCount),
                           solution_count=int(model.SolCount)))
        if model.SolCount and (best is None or model.ObjVal < best[0]):
            best = (float(model.ObjVal), np.asarray(model.getAttr("X")), int(model.SolCount))
        if model.Status not in (gp.GRB.INF_OR_UNBD, gp.GRB.UNBOUNDED, gp.GRB.NUMERIC):
            bound = float(model.ObjBound)
            if abs(bound) < gp.GRB.INFINITY:
                best_bound = bound if best_bound is None else max(best_bound, bound)
        if (model.Status == gp.GRB.OPTIMAL and best is not None and best[0] == best_bound
                or finished >= deadline - 0.05 and model.Status == gp.GRB.TIME_LIMIT):
            break
        if finished >= deadline:
            break
        if model.Status == gp.GRB.INFEASIBLE:
            raise ValueError("The complete solver contradicted a verified feasible start")

        model.reset()
        attempt = len(stages)
        if best is not None:
            model.setAttr("Start", best[1])
        model.Params.Cuts = 0
        model.Params.NumericFocus = min(attempt, 3)
        model.Params.NodefileStart = .05
        model.Params.MIPFocus = attempt % 4
        model.Params.Seed = 1 + attempt
        model.Params.Method = int(attempt % 2 == 0)
    if not stages or best is None or best_bound is None:
        raise ValueError(("Native search failed to provide an incumbent and a finite bound", stages))
    return best, best_bound, stages

import json
import math
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB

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

def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current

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
    model.Params.TimeLimit = 3600
    model.Params.Threads = 2
    return model

def check_solution(data, solution, tolerance=1e-5):
    """Re-evaluate every HDR constraint (9a-f, 10a-g) from exported values."""
    groups = {tag: {"count": 0, "maximum_violation": 0.0} for tag in
              ("9a", "9b", "9c", "9d", "9e", "9f", "10a", "10b", "10c", "10d", "10e", "10f", "10g")}
    failures = []

    def add(tag, name, violation):
        violation = float(violation)
        if not math.isfinite(violation):
            raise ValueError("Nonfinite residual: " + name)
        violation = max(0.0, violation)
        groups[tag]["count"] += 1
        groups[tag]["maximum_violation"] = max(groups[tag]["maximum_violation"], violation)
        if violation > tolerance and len(failures) < 50:
            failures.append({"group": tag, "constraint": name, "violation": violation})

    def value(field, *keys):
        number = float(solution[field][",".join(map(str, keys))])
        if not math.isfinite(number):
            raise ValueError("Nonfinite decision value: " + field)
        return number

    try:
        root, shelters, centers, modalities = data["r"], data["I"], data["J"], data["L"]
        nodes, parent, stack = [], {}, [root]
        while stack:
            node = stack.pop()
            if node in nodes:
                raise ValueError("Scenario graph is not a rooted tree")
            nodes.append(node)
            for child in _lookup(data["C"], node, "C"):
                if child in parent or child == root:
                    raise ValueError("Scenario graph has a cycle or multiple parents")
                parent[child] = node
                stack.append(child)
        for node in nodes:
            is_root = node == root
            prefix, domain = ("9", "9f") if is_root else ("10", "10g")
            for i in shelters:
                unmet = value("w_i", node, i)
                demand = float(_lookup(data["d_ri"], i, "d_ri") if is_root else _dig(data["d_ni"], [node, i], "d_ni"))
                add(prefix+"a", f"demand[{node},{i}]", demand-sum(value("y_ij", node, i, j) for j in centers)-unmet)
                add(domain, f"w_nonnegative[{node},{i}]", -unmet)
                for j in centers:
                    add(domain, f"y_nonnegative[{node},{i},{j}]", -value("y_ij", node, i, j))
            for j in centers:
                inventory, capacity, production = (value(key, node, j) for key in ("x_nj^I", "x_nj^C", "v_j"))
                previous_inventory = float(_lookup(data["I_j"], j, "I_j")) if is_root else value("x_nj^I", parent[node], j)
                previous_capacity = float(_lookup(data["C_j"], j, "C_j")) if is_root else value("x_nj^C", parent[node], j)+sum(float(_dig(data["K_jℓ"], [j, ell], "K_jℓ"))*value("z_nℓ", parent[node], ell) for ell in modalities)
                add(prefix+"b", f"inventory[{node},{j}]", abs(inventory-previous_inventory+sum(value("y_ij", node, i, j) for i in shelters)-production))
                add(prefix+"c", f"production_capacity[{node},{j}]", production-capacity)
                add(prefix+"d", f"capacity_transition[{node},{j}]", abs(capacity-previous_capacity))
                for field, number in (("inventory", inventory), ("capacity", capacity), ("production", production)):
                    add(domain, f"{field}_nonnegative[{node},{j}]", -number)
            add(prefix+"e", f"one_modality[{node}]", sum(value("z_nℓ", node, ell) for ell in modalities)-1)
            for ell in modalities:
                activation = value("z_nℓ", node, ell)
                add(domain, f"z_binary[{node},{ell}]", max(-activation, activation-1, abs(activation-round(activation))))
                if not is_root:
                    add("10f", f"persistent_activation[{node},{ell}]", value("z_nℓ", parent[node], ell)-activation)
    except (KeyError, TypeError, ValueError, OverflowError) as exc:
        return {"passed": False, "scope": "all_HDR_constraints", "error": str(exc), "groups": groups, "failures": failures}
    return {"passed": not failures, "scope": "all_HDR_constraints", "tolerance": tolerance,
            "groups": groups, "checked_constraint_groups": len(groups), "failures": failures,
            "maximum_violation": max(g["maximum_violation"] for g in groups.values())}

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

"""Two-center hurricane relief tree with common root inventory and expansion decisions."""
def relief_samples(d,n,seed):
    if len(d['I'])!=2 or len(d['J'])!=2 or n<1:raise ValueError('Sampled tree requires two demand points, two supply centers, and at least one scenario')
    for k in ('d_ni','q_nj','f_nij','C','bar_p'):d.pop(k)
    d['relief_leaf_samples']=dict(count=n,seed=seed,scheme='continuous_uniform_demand_then_production_then_shipping_v1',leaf_names='n1..nN, in draw order',conditional_probability=1/n);return d

def relief_data(d):
    import numpy as np,random
    I,J,L=d['I'],d['J'],d['L'];root=d['r'];
    if len(I)!=2 or len(J)!=2 or len(L)!=2:raise ValueError('Two centers, demand points and expansion types are required')
    def vec(mapping,axis):return np.array([mapping[key] for key in axis],float)
    def mat(mapping,first,second):return np.asarray([vec(mapping[k],second) for k in first],float)
    if 'relief_leaf_samples' in d:
        s=d['relief_leaf_samples'];N=s['count'];rng=random.Random(s['seed']);
        if N<1 or s['scheme']!='continuous_uniform_demand_then_production_then_shipping_v1' or s['conditional_probability']!=1/N:raise ValueError('Invalid scenario encoding')
        demand=np.fromiter((rng.uniform(4,14) for _ in range(2*N)),float,2*N).reshape(N,2);q=np.fromiter((rng.uniform(.2,1) for _ in range(2*N)),float,2*N).reshape(N,2);f=np.fromiter((rng.uniform(.3,3.5) for _ in range(4*N)),float,4*N).reshape(N,2,2);p=np.full(N,1/N);leaf=None
    else:
        leaf=d['C'][root];N=len(leaf);p=vec(d['bar_p'][root],leaf);demand=np.array([vec(d['d_ni'][k],I) for k in leaf]);q=np.array([vec(d['q_nj'][k],J) for k in leaf]);f=np.array([mat(d['f_nij'][k],I,J) for k in leaf]);assert all(d['C'][l]==[] for l in leaf)
    dv=np.vstack([vec(d['d_ri'],I),demand]);qv=np.vstack([vec(d['q_rj'],J),q]);fv=np.concatenate([mat(d['f_rij'],I,J)[None],f]);K=mat(d['K_jℓ'],J,L);b=dict(d=d,I=I,J=J,L=L,r=root,leaf=leaf,N=N,p=p,demand=dv,q=qv,f=fv,B=vec(d['b_i'],I),I0=vec(d['I_j'],J),C=vec(d['C_j'],J),g=vec(d['g_j'],J),cost=vec(d['c_ℓ'],L),K=K)
    if (b['cost']<0).any() or (b['g']<0).any() or (qv<0).any() or (dv<0).any() or (fv<0).any() or (p<0).any() or abs(p.sum()-1)>1e-7:raise ValueError('Invalid probabilities or relief costs')
    return b

def relief_prices(b):
    import numpy as np
    # Dual cells change at horizontal/vertical tariffs or at the cost-difference lines for the two centers.
    n=b['N'];D=b['demand'][1:];f=b['f'][1:];q=b['q'][1:];g=np.minimum(b['g'],f.min(1));cost=np.concatenate((f-g[:,None,:],f+q[:,None,:]),axis=2);X=[cost[:,0,k] for k in range(4)]+[np.full(n,b['B'][0])];Y=[cost[:,1,k] for k in range(4)]+[np.full(n,b['B'][1])];pairs=[(x,y) for x in X for y in Y]
    for j in range(2):
        delta=f[:,0,j]-f[:,1,j];pairs.extend((x,x-delta) for x in X);pairs.extend((y+delta,y) for y in Y)
    count=len(pairs);base=np.empty((3,n,count));grad=np.empty((2,n,count));caps=[b['C'],b['C']+b['K'][:,0],b['C']+b['K'][:,1]]
    for k,(x,y) in enumerate(pairs):
        invalid=(x>b['B'][0]+1e-10)|(y>b['B'][1]+1e-10);mu=np.maximum(0,np.maximum(x[:,None]-cost[:,0],y[:,None]-cost[:,1]));grad[0,:,k]=g[:,0]-mu[:,0];grad[1,:,k]=g[:,1]-mu[:,1];dy=x*D[:,0]+y*D[:,1]
        for i,cap in enumerate(caps):base[i,:,k]=np.where(invalid,-np.inf,dy-mu[:,2]*cap[0]-mu[:,3]*cap[1])
    return base,grad

def relief_master(b,base,grad,dead):
    import numpy as np,gurobipy as gp,time
    p=b['p'];index=np.arange(len(p));res=[];global_lb=float('inf');count=0
    def oracle(i,A):
        # Choose one supported dual extreme point in every leaf. Their probability weighted average is a global subgradient.
        vals=base[i]+A[0]*grad[0]+A[1]*grad[1];choice=vals.argmax(1);value=p@vals[index,choice];s=np.array([p@g[index,choice] for g in grad]);return float(value),s
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.start()
        for i,z in enumerate(([0,0],[1,0],[0,1])):
            best=float('inf');ans=None;iterations=0
            with gp.Model(env=env) as m:
                A=m.addMVar(2);prod=m.addMVar(2,ub=b['C']);y=m.addMVar((2,2));w=m.addMVar(2);rec=m.addVar(lb=0);m.addConstr(A==b['I0']+prod-y.sum(axis=0));m.addConstr(w+y.sum(axis=1)>=b['demand'][0]);m.setObjective(b['g']@A+b['q'][0]@prod+(b['f'][0]*y).sum()+b['B']@w+2.*float(b['cost']@z)+rec);lb=-float('inf')
                for iteration in range(180):
                    if time.monotonic()>=dead-25:raise TimeoutError('Relief master reached its instance deadline')
                    m.optimize();assert m.Status==2;lb=float(m.ObjVal);x=np.array(A.X);true,slope=oracle(i,x);upper=lb-rec.X+true;iterations+=1
                    if upper<best:best=upper;ans=(x.copy(),np.asarray(prod.X).copy(),np.asarray(y.X).copy(),np.asarray(w.X).copy(),np.array(z))
                    if best-lb<=max(2.e-7,2.e-8*abs(best)):break
                    m.addConstr(rec>=true+slope@(A-x))
                global_lb=min(global_lb,lb);res.append((best,ans,iterations,lb));count+=iterations
    winner=min(res,key=lambda a:a[0]);return winner[1],global_lb,dict(root_policies=[dict(incumbent=r[0],lower=r[3],cuts_solved=r[2]) for r in res],enumerated_policies=3,lower_bound=global_lb,iterations=count)

def relief_transport(b,root):
    import numpy as np
    A,V0,Y0,W0,z=root
    N=b['N'];D=b['demand'][1:]
    holding=np.minimum(b['g'],b['f'][1:].min(1))
    cost=np.concatenate((b['f'][1:]-holding[:,None,:],b['f'][1:]+b['q'][1:,None,:]),axis=2).transpose(0,2,1)
    # An unmet unit at either demand point pays its own shortage penalty.
    shortage=np.broadcast_to(b['B'],(N,1,2))
    c=np.concatenate((cost,shortage),axis=1)
    caps=b['C']+b['K']@z
    left=np.column_stack((np.broadcast_to(np.r_[A,caps],(N,4)),D.sum(axis=1)))
    unmet=D.copy();flow=np.zeros_like(c);idx=np.arange(N);tol=1e-9
    # With two destinations every simple augmenting path is direct or displaces one previous shipment.
    for _ in range(40):
        if unmet.max()<=tol:break
        open_source=np.where(left[:,:,None]>tol,c,np.inf);origin=open_source.argmin(1);direct=open_source.min(1);path=np.where(unmet>tol,direct,np.inf);swap=[];inter=[]
        for i in (0,1):
            # Revisiting the first source is a cycle. Roundoff can price this
            # cycle below its identical direct path and keep moving tiny loads.
            eligible=(flow[:,:,i]>tol)&(np.arange(c.shape[1])!=origin[:,i,None])
            diff=np.where(eligible,c[:,:,1-i]-c[:,:,i],np.inf)
            via=diff.argmin(1);swap.append(via)
            inter.append(np.where(unmet[:,1-i]>tol,direct[:,i]+diff[idx,via],np.inf))
        choice=np.column_stack([path,inter[0],inter[1]]).argmin(1);i=choice%2;j=np.where(choice<2,i,1-i);a=origin[idx,i];via=np.where(i==0,swap[0],swap[1]);amount=np.minimum(left[idx,a],unmet[idx,j]);amount=np.where(choice<2,amount,np.minimum(amount,flow[idx,via,i]));flow[idx,a,i]+=amount;sw=np.flatnonzero(choice>=2);flow[sw,via[sw],i[sw]]-=amount[sw];flow[sw,via[sw],j[sw]]+=amount[sw];left[idx,a]-=amount;unmet[idx,j]-=amount
    if unmet.max()>1.e-7:raise ValueError('Batched transport did not satisfy all relief demand')
    y=(flow[:,:2,:]+flow[:,2:4,:]).transpose(0,2,1);prod=flow[:,2:4,:].sum(2);I=A+prod-y.sum(1)
    # The original demand constraint permits surplus deliveries. Where shipping unused stock costs less than holding it, dispatch the remainder to the least expensive shelter.
    cheapest=b['f'][1:].argmin(1)
    for center in (0,1):
        wasted=np.where(holding[:,center]<b['g'][center],I[:,center],0.);y[idx,cheapest[:,center],center]+=wasted;I[:,center]-=wasted
    w=flow[:,4:,:].sum(1);return dict(xI=np.vstack([A,I]),xC=np.vstack([b['C'],np.broadcast_to(caps,(N,2))]),v=np.vstack([V0,prod]),w=np.vstack([W0,w]),y=np.concatenate([Y0[None],y]),z=np.broadcast_to(z,(N+1,2)).copy())

def relief_layout(b):
    import numpy as np
    n=b['N']+1;ix={};off=0
    for k,shape in [('xI',(n,2)),('xC',(n,2)),('v',(n,2)),('w',(n,2)),('y',(n,2,2)),('z',(n,2))]:
        sz=int(np.prod(shape));ix[k]=np.arange(off,off+sz,dtype=np.int32).reshape(shape);off+=sz
    return ix,off

def relief_objective(b,a):
    import numpy as np
    return float(np.r_[1,b['p']]@((a['xI']*b['g']).sum(1)+(a['v']*b['q']).sum(1)+(a['y']*b['f']).sum((1,2))+(a['w']*b['B']).sum(1)+(a['z']*b['cost']).sum(1)))

def relief_check(d,sol):
    import numpy as np,math
    b=relief_data(d);ix,nv=relief_layout(b);names={'xI':'x_nj^I','xC':'x_nj^C','v':'v_j','w':'w_i','y':'y_ij','z':'z_nℓ'};prem={'xI':'x_I','xC':'x_C','v':'v','w':'w','y':'y','z':'z'};N=b['N'];a={}
    if 'relief_decisions' in sol:a={k:np.asarray(sol['relief_decisions'][k],float) for k in ix}
    else:
        dv=sol.get('decision_values',sol.get('variables'));nodes=[b['r'],*(b['leaf'] if b['leaf'] is not None else [f'n{i+1}' for i in range(N)])];axes={'xI':[b['J']],'xC':[b['J']],'v':[b['J']],'w':[b['I']],'y':[b['I'],b['J']],'z':[b['L']]}
        for k,ind in ix.items():
            arr=np.zeros(ind.shape);m=dv if dv is not None else sol[names[k]]
            for pos in np.ndindex(ind.shape):
                labels=[nodes[pos[0]],*[v[i] for v,i in zip(axes[k],pos[1:])]];key=prem[k]+'_'+'_'.join(labels) if dv is not None else ','.join(labels);arr[pos]=m[key]
            a[k]=arr
    obj=float(sol.get('objective_value',sol.get('objective')))
    if not math.isfinite(obj) or any(v.shape!=ix[k].shape or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Nonfinite relief decisions, shape or objective')
    X,C,v,w,y,z=(a[k] for k in ('xI','xC','v','w','y','z'));peak=0.;bad={}
    def test(k,err):
        nonlocal peak
        mx=float(np.asarray(err).max(initial=0));peak=max(mx,peak)
        if mx>1e-5:bad[k]=mx
    for k,vals in a.items():test(k+'_nonnegative',-vals)
    test('installed_binary',abs(z-np.rint(z)));test('installed_upper',z-1);test('coverage',b['demand']-y.sum(2)-w);test('root_inventory',abs(X[0]-b['I0']+y[0].sum(0)-v[0]));test('leaf_inventory',abs(X[1:]-X[0]+y[1:].sum(1)-v[1:]));test('capacity',v-C);test('root_capacity',abs(C[0]-b['C']));test('expanded_capacity',abs(C[1:]-C[0]-b['K']@z[0]));test('at_most_one',z.sum(1)-1);test('expansion_persistence',z[0]-z[1:]);actual=relief_objective(b,a);test('objective',abs(obj-actual));return dict(passed=not bad,method='original_two_stage_relief_demand_stock_capacity_expansion_persistence_and_expected_cost',variables=nv,constraints=9+11*N,max_violation=peak,violations=bad,objective_recomputed=actual)

def relief_matrix(b,ix,nv):
    import numpy as np
    from scipy import sparse
    N=b['N'];K=N+1;XI,XC,V,W,Y,Z=ix.values();rr=[];cc=[];vv=[];rhs=[];sense=[];off=0
    def row(shape,value,sgn,*terms):
        nonlocal off
        size=int(np.prod(shape));ids=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size;rhs.append(np.broadcast_to(value,shape).ravel());sense.append(np.full(size,sgn,dtype='S1'))
        for c,x,*many in terms:
            r,c,x=np.broadcast_arrays(ids[...,None] if many else ids,c,x);rr.append(r.ravel());cc.append(c.ravel());vv.append(x.astype(float,copy=False).ravel())
    row((K,2),b['demand'],'>',(Y,1,1),(W,1));row((2,),b['I0'],'=',(XI[0],1),(Y[0].T,1,1),(V[0],-1));row((N,2),0,'=',(XI[1:],1),(XI[0],-1),(Y[1:].transpose(0,2,1),1,1),(V[1:],-1));row((K,2),0,'<',(V,1),(XC,-1));row((2,),b['C'],'=',(XC[0],1));row((N,2),0,'=',(XC[1:],1),(XC[0],-1),(np.broadcast_to(Z[0],(2,2)),-b['K'],1));row((K,),1,'<',(Z,1,1));row((N,2),0,'<',(Z[0],1),(Z[1:],-1));prob=np.r_[1,b['p']];objective=np.zeros(nv);objective[XI]=prob[:,None]*b['g'];objective[V]=prob[:,None]*b['q'];objective[Y]=prob[:,None,None]*b['f'];objective[W]=prob[:,None]*b['B'];objective[Z]=prob[:,None]*b['cost'];nz=np.flatnonzero(objective);row((1,),0,'=',(nz,objective[nz],1),(nv,-1));mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,nv+1)).tocsc();return mat,np.concatenate(rhs),np.concatenate(sense)

def solve_relief(data,limit=3600,reference=None):
    import numpy as np,gurobipy as gp,os,time
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=relief_data(data);ix,nv=relief_layout(b)
    if reference is None:
        base,grad=relief_prices(b);root,lower,proof=relief_master(b,base,grad,deadline);del base,grad;plan=relief_transport(b,root)
    else:
        ref,lower,proof=reference;plan={k:v.copy() for k,v in ref.items()};shifts=plan['xC']-plan['xC'][0];plan['xC'][:]=b['C']+shifts
    objval=relief_objective(b,plan);warm=np.zeros(nv+1)
    for k,j in ix.items():warm[j]=plan[k]
    warm[-1]=objval;mat,rhs,sense=relief_matrix(b,ix,nv);vt=np.full(nv+1,b'C');vt[ix['z']]=b'B';ub=np.full(nv+1,gp.GRB.INFINITY);ub[ix['z']]=1;lb=np.zeros(nv+1);lb[-1]=max(0,lower-2e-7);objective=np.zeros(nv+1);objective[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=objective,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,vt,ub,lb
            m.Params.Presolve=0
            m.setAttr('Start',warm)
            stages=[]
            if os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1":
                _reference_tune(m)
                (value,v,count),bound,stages=_reference_search(m,None,deadline,gp)
            else:
                m.Params.MIPGap=1e-6
                m.Params.TimeLimit=max(0.,deadline-time.monotonic()-18)
                m.optimize()
                if not m.SolCount:raise ValueError(f'No native hurricane-relief incumbent; status {m.Status}')
                v=np.asarray(m.getAttr('X'));value=float(m.ObjVal);bound=float(m.ObjBound)
            md=dict(raw_status=m.Status,native_search_stages=stages,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit)
    out={k:v[j] for k,j in ix.items()};sol=dict(status=('optimal' if stages else 'optimal_within_gurobi_tolerance') if md['raw_status']==2 and (not stages or value==bound) else 'feasible_not_proven_optimal',objective_value=value,best_bound=bound,mip_gap=abs(value-bound)/max(1,abs(value)),solver_metadata=md,optimality_certificate=dict(proof,method='Enumerate all three shared root expansion policies. A master LP over shared initial stocks adds valid probability-weighted supporting cuts from the exact dual transportation prices in every leaf.',certified_absolute_gap=max(0.,value-lower)),relief_decisions={k:v.tolist() for k,v in out.items()});sol['validation']=relief_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol,(out,lower,proof)

def solve(data):
    if "relief_leaf_samples" in data:return solve_relief(data)[0]
    start_time = time_module.time()

    r = data["r"]
    I = _require_list(data, "I")
    J = _require_list(data, "J")
    L = _require_list(data, "L")
    C = _require_dict(data, "C")
    bar_p = _require_dict(data, "bar_p")
    d_ri = _require_dict(data, "d_ri")
    d_ni = _require_dict(data, "d_ni")
    I_j = _require_dict(data, "I_j")
    C_j = _require_dict(data, "C_j")
    g_j = _require_dict(data, "g_j")
    q_rj = _require_dict(data, "q_rj")
    q_nj = _require_dict(data, "q_nj")
    f_rij = _require_dict(data, "f_rij")
    f_nij = _require_dict(data, "f_nij")
    b_i = _require_dict(data, "b_i")
    c_l = _require_dict(data, "c_ℓ")
    K_jl = _require_dict(data, "K_jℓ")

    nodes = []
    stack = [r]
    while stack:
        node = stack.pop()
        if node in nodes:
            continue
        nodes.append(node)
        for child in _lookup(C, node, "C"):
            stack.append(child)

    parent = {}
    for node in nodes:
        for child in _lookup(C, node, "C"):
            parent[child] = node

    if r in parent:
        raise ValueError("Root r cannot have a parent.")

    probability = {r: 1.0}
    queue = [r]
    while queue:
        node = queue.pop(0)
        for child in _lookup(C, node, "C"):
            probability[child] = probability[node] * float(_dig(bar_p, [node, child], "bar_p"))
            queue.append(child)

    model = _new_model("HDR_MSILP")
    model.ModelSense = GRB.MINIMIZE

    x_I = {}
    x_C = {}
    v = {}
    w = {}
    y = {}
    z = {}

    for node in nodes:
        for j in J:
            x_I[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_I_{node}_{j}")
            x_C[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"x_C_{node}_{j}")
            v[(node, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"v_{node}_{j}")
        for i in I:
            w[(node, i)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"w_{node}_{i}")
            for j in J:
                y[(node, i, j)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{node}_{i}_{j}")
        for ell in L:
            z[(node, ell)] = model.addVar(vtype=GRB.BINARY, name=f"z_{node}_{ell}")

    model.setObjective(
        gp.quicksum(
            probability[node]
            * (
                gp.quicksum(float(_lookup(g_j, j, "g_j")) * x_I[(node, j)] for j in J)
                + gp.quicksum(
                    (float(_lookup(q_rj, j, "q_rj")) if node == r else float(_dig(q_nj, [node, j], "q_nj")))
                    * v[(node, j)]
                    for j in J
                )
                + gp.quicksum(
                    (float(_dig(f_rij, [i, j], "f_rij")) if node == r else float(_dig(f_nij, [node, i, j], "f_nij")))
                    * y[(node, i, j)]
                    for i in I
                    for j in J
                )
                + gp.quicksum(float(_lookup(b_i, i, "b_i")) * w[(node, i)] for i in I)
                + gp.quicksum(float(_lookup(c_l, ell, "c_ℓ")) * z[(node, ell)] for ell in L)
            )
            for node in nodes
        )
    )

    for node in nodes:
        for i in I:
            demand_value = float(_lookup(d_ri, i, "d_ri")) if node == r else float(_dig(d_ni, [node, i], "d_ni"))
            model.addConstr(gp.quicksum(y[(node, i, j)] for j in J) + w[(node, i)] >= demand_value)

        if node == r:
            for j in J:
                model.addConstr(
                    x_I[(node, j)] == float(_lookup(I_j, j, "I_j")) - gp.quicksum(y[(node, i, j)] for i in I) + v[(node, j)]
                )
                model.addConstr(v[(node, j)] <= x_C[(node, j)])
                model.addConstr(x_C[(node, j)] == float(_lookup(C_j, j, "C_j")))
        else:
            parent_node = parent[node]
            for j in J:
                model.addConstr(
                    x_I[(node, j)] == x_I[(parent_node, j)] - gp.quicksum(y[(node, i, j)] for i in I) + v[(node, j)]
                )
                model.addConstr(v[(node, j)] <= x_C[(node, j)])
                model.addConstr(
                    x_C[(node, j)] == x_C[(parent_node, j)] + gp.quicksum(float(_dig(K_jl, [j, ell], "K_jℓ")) * z[(parent_node, ell)] for ell in L)
                )

        model.addConstr(gp.quicksum(z[(node, ell)] for ell in L) <= 1.0)

        if node != r:
            parent_node = parent[node]
            for ell in L:
                model.addConstr(z[(parent_node, ell)] <= z[(node, ell)])

    model.optimize()

    has_solution = model.SolCount > 0
    result = {
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_nj^I": {f"{node},{j}": (x_I[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "x_nj^C": {f"{node},{j}": (x_C[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "v_j": {f"{node},{j}": (v[(node, j)].X if has_solution else None) for node in nodes for j in J},
        "w_i": {f"{node},{i}": (w[(node, i)].X if has_solution else None) for node in nodes for i in I},
        "y_ij": {f"{node},{i},{j}": (y[(node, i, j)].X if has_solution else None) for node in nodes for i in I for j in J},
        "z_nℓ": {f"{node},{ell}": (z[(node, ell)].X if has_solution else None) for node in nodes for ell in L},
    }
    result["validation"] = check_solution(data, result) if has_solution else {"passed": False, "reason": "no_incumbent"}
    return result

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
