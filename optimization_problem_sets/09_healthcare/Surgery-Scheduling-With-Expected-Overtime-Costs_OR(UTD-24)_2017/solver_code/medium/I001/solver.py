from __future__ import annotations
#!/usr/bin/env python3
__doc__ = """Exact canonical finite-sample scheduling MILP; diagonal indices are retained."""
import argparse
import json
import math
import time
import signal
from itertools import product
import gurobipy as gp
from gurobipy import GRB

def field(data, path):
    cur = data
    for part in path.split('.'):
        if not isinstance(cur, dict) or part not in cur:
            raise ValueError('Missing required field: ' + path)
        cur = cur[part]
    return cur

def validate(p):
    if p.get("surgery_policy_layout")=="observable-first-duration-f64-v1" and "d" not in p:
        p=dict(p,d=operating_arrays(p)["d"].tolist())
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(field(p, 'metadata.' + key), str):
            raise ValueError('metadata.' + key + ' must be a string')
    if p['metadata']['size'] not in ('small', 'medium', 'large'):
        raise ValueError('Invalid metadata.size')
    for key in ('scale', 'seed'):
        if type(field(p, 'metadata.' + key)) is not int:
            raise ValueError('metadata.' + key + ' must be an integer')
    if p['metadata']['scale'] < 1:
        raise ValueError('metadata.scale must be positive')
    for key in ('I', 'A', 'R'):
        x = field(p, 'sets.' + key)
        if not isinstance(x, list) or any(not isinstance(t, str) for t in x) or len(set(x)) != len(x):
            raise ValueError('sets.' + key + ' must contain distinct string labels')
    ns = field(p, 'N_s')
    if type(ns) is not int or ns < 1:
        raise ValueError('N_s must be a positive integer')
    ni, na, nr = (len(p['sets'][k]) for k in ('I', 'A', 'R'))
    def array(x, dims, path, mode='real'):
        if dims:
            if not isinstance(x, list) or len(x) != dims[0]:
                raise ValueError(path + ': expected array length ' + str(dims[0]))
            for k, v in enumerate(x):
                array(v, dims[1:], path + '[' + str(k) + ']', mode)
        else:
            if type(x) not in (int, float) or not math.isfinite(x):
                raise ValueError(path + ': expected finite real number')
            if mode == 'binary' and (type(x) is not int or x not in (0, 1)):
                raise ValueError(path + ': expected integer 0 or 1')
            if mode == 'nonnegative' and x < 0:
                raise ValueError(path + ': expected nonnegative number')
    specs = {'d': ((ni, ns), 'nonnegative'), 'kappa_A': ((ni, na), 'binary'), 'kappa_R': ((ni, nr), 'binary')}
    for k in ('c_a', 'c_oa', 't_start', 't_end'):
        specs[k] = ((na,), 'real')
    for k in ('g', 'w'):
        specs[k] = ((na,), 'binary')
    for k in ('c_r', 'c_or'):
        specs[k] = ((nr,), 'real')
    for k in ('M', 'M_seq', 'M_anesth', 'M_room', 'T_end'):
        specs[k] = ((), 'real')
    for k, (dims, mode) in specs.items():
        array(field(p, k), dims, k, mode)

def build(p):
    m = gp.Model('canonical_finite_sample_scheduling')
    m.Params.Threads = 2
    I, A, R = (range(len(p['sets'][k])) for k in ('I', 'A', 'R'))
    N = range(1, p['N_s'] + 1)
    families = {}
    def variables(name, axes, binary=False):
        v = m.addVars(*axes, vtype=GRB.BINARY if binary else GRB.CONTINUOUS,
                      lb=0, ub=1 if binary else GRB.INFINITY, name=name)
        families[name] = v
        return v
    x = variables('x', (I, A), True)
    y = variables('y', (A,), True)
    z = variables('z', (I, R), True)
    v = variables('v', (R,), True)
    u = variables('u', (I, I), True)
    alpha = variables('alpha', (I, I, A), True)
    beta = variables('beta', (I, I, R), True)
    s = variables('s', (I,))
    S = variables('S', (I, N))
    OA = variables('O_A', (A, N))
    OR = variables('O_R', (R, N))
    q = gp.quicksum
    m.setObjective(q(p['c_r'][r]*v[r] for r in R) + q(p['c_a'][a]*y[a] for a in A)
                   + (q(p['c_oa'][a]*OA[a,n] for a,n in product(A,N))
                      + q(p['c_or'][r]*OR[r,n] for r,n in product(R,N)))/p['N_s'], GRB.MINIMIZE)
    def c(expr, name, *idx):
        m.addConstr(expr, name=name + '[' + ','.join(map(str, idx)) + ']')
    for a in A:
        c(y[a] <= p['w'][a], 'on_call_availability', a)
    for i in I:
        c(q(x[i,a] for a in A) == 1, 'anesthesiologist_assignment', i)
        c(q(z[i,r] for r in R) == 1, 'room_assignment', i)
        for a in A:
            c(x[i,a] <= p['g'][a]+y[a], 'anesthesiologist_availability', i,a)
            c(s[i] >= p['t_start'][a]-p['M']*(1-x[i,a]), 'scheduled_shift_start', i,a)
            c(x[i,a] <= p['kappa_A'][i][a], 'anesthesiologist_compatibility', i,a)
        for r in R:
            c(z[i,r] <= v[r], 'room_activation', i,r)
            c(z[i,r] <= p['kappa_R'][i][r], 'room_compatibility', i,r)
    # A surgery cannot precede itself. Source sequencing semantics and dual exclude i=j.
    for i in I:
        u[i,i].UB = 0
        for a in A: alpha[i,i,a].UB = 0
        for r in R: beta[i,i,r].UB = 0
    for i,j in product(I,I):
        if i == j:
            continue
        c(u[i,j]+u[j,i] <= 1, 'precedence_antisymmetry', i,j)
        for h in I:
            if h == i or h == j:
                continue
            c(u[i,h] >= u[i,j]+u[j,h]-1, 'precedence_transitivity', i,j,h)
        for a in A:
            pair = alpha[i,j,a]+alpha[j,i,a]
            c(alpha[i,j,a] <= u[i,j], 'anesthesiologist_precedence_link', i,j,a)
            c(pair <= x[i,a], 'anesthesiologist_pair_upper_i', i,j,a)
            c(pair <= x[j,a], 'anesthesiologist_pair_upper_j', i,j,a)
            c(pair >= x[i,a]+x[j,a]-1, 'anesthesiologist_pair_lower', i,j,a)
        for r in R:
            pair = beta[i,j,r]+beta[j,i,r]
            c(beta[i,j,r] <= u[i,j], 'room_precedence_link', i,j,r)
            c(pair <= z[i,r], 'room_pair_upper_i', i,j,r)
            c(pair <= z[j,r], 'room_pair_upper_j', i,j,r)
            c(pair >= z[i,r]+z[j,r]-1, 'room_pair_lower', i,j,r)
            for a in A:
                c(alpha[i,j,a] >= x[i,a]+x[j,a]+beta[i,j,r]-2, 'room_to_anesthesiologist_sequence', i,j,r,a)
                c(beta[i,j,r] >= z[i,r]+z[j,r]+alpha[i,j,a]-2, 'anesthesiologist_to_room_sequence', i,j,r,a)
        for n in N:
            c(S[j,n] >= S[i,n]+p['d'][i][n-1]-p['M_seq']*(1-u[i,j]), 'sample_sequencing', i,j,n)
    for i,n in product(I,N):
        c(S[i,n] >= s[i], 'actual_after_scheduled', i,n)
        for a in A:
            c(OA[a,n] >= S[i,n]+p['d'][i][n-1]-p['t_end'][a]-p['M_anesth']*(1-x[i,a]+y[a]), 'anesthesiologist_overtime', i,a,n)
        for r in R:
            c(OR[r,n] >= S[i,n]+p['d'][i][n-1]-p['T_end']-p['M_room']*(1-z[i,r]), 'room_overtime', i,r,n)
    m.update()
    return m, families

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

"""Finite-sample surgery scheduling. Copies each native recourse row across samples."""
def surgery_template(p, build):
    import numpy as np
    single=dict(p,N_s=1,d=[[row[0]] for row in p['d']]);m,_=build(single)
    try:
        variables=m.getVars();names=[v.VarName for v in variables];first=next(i for i,name in enumerate(names) if name.startswith('S['));vt=m.getAttr('VType');lb=m.getAttr('LB');ub=m.getAttr('UB');cost=m.getAttr('Obj');groups=[]
        for row in m.getConstrs():
            exp=m.getRow(row);terms=[(exp.getVar(i).index,exp.getCoeff(i)) for i in range(exp.size())];tag,br=row.ConstrName.split('[');indices=[int(t) for t in br[:-1].split(',')]
            dynamic=any(j>=first for j,c in terms);duration=indices[0] if tag in ('sample_sequencing','anesthesiologist_overtime','room_overtime') else None
            groups.append((row.ConstrName,row.Sense,row.RHS,terms,dynamic,duration))
        return dict(names=names,first=first,vt=vt,lb=lb,ub=ub,cost=cost,groups=groups)
    finally:m.dispose()

def surgery_cost(p,xs,zs,y,order):
    import numpy as np
    d=np.asarray(p['d']);n,ns=d.shape;aa=len(y);rr=len(p['sets']['R']);x=np.eye(aa,dtype=int)[xs];z=np.eye(rr,dtype=int)[zs];v=z.max(axis=0);u=np.zeros((n,n),int);u[0,1]=order==1;u[1,0]=order==-1
    start=np.maximum(0.,(np.asarray(p['t_start'])[None,:]-p['M']*(1-x)).max(axis=1));s=np.broadcast_to(start[:,None],d.shape).copy()
    # The two difference constraints define the earliest feasible sample starts.
    for _ in range(2):
        for i,j in ((0,1),(1,0)):s[j]=np.maximum(s[j],s[i]+d[i]-p['M_seq']*(1-u[i,j]))
    for i,j in ((0,1),(1,0)):
        if np.any(s[j]+1.e-8<s[i]+d[i]-p['M_seq']*(1-u[i,j])):return None
    finish=s+d
    oa=np.array([np.maximum(0.,(finish-np.asarray(p['t_end'])[a]-p['M_anesth']*(1-x[:,a]+y[a])[:,None]).max(axis=0)) for a in range(aa)])
    oroom=np.array([np.maximum(0.,(finish-p['T_end']-p['M_room']*(1-z[:,r])[:,None]).max(axis=0)) for r in range(rr)])
    value=float(np.dot(p['c_r'],v)+np.dot(p['c_a'],y)+np.dot(p['c_oa'],oa.mean(axis=1))+np.dot(p['c_or'],oroom.mean(axis=1)))
    return value,dict(x=x,y=y,z=z,v=v,u=u,alpha=u[:,:,None]*x[:,None,:]*x[None,:,:],beta=u[:,:,None]*z[:,None,:]*z[None,:,:],s=start,S=s,O_A=oa,O_R=oroom)

def surgical_policies(p):
    import itertools,numpy as np
    n,ns=np.shape(p['d']);aa=len(p['sets']['A']);rr=len(p['sets']['R']);best=None;count=0
    if n!=2 or min(p['c_r']+p['c_oa']+p['c_or'])<0:raise ValueError('Finite policy enumeration requires two surgeries and nonnegative activation and overtime costs')
    for ys in itertools.product(*(range(w+1) for w in p['w'])):
        y=np.asarray(ys);setsA=[np.flatnonzero(np.asarray(row)*(np.asarray(p['g'])+y)>0) for row in p['kappa_A']];setsR=[np.flatnonzero(row) for row in p['kappa_R']]
        for xs in itertools.product(*setsA):
            for zs in itertools.product(*setsR):
                orders=(-1,1) if xs[0]==xs[1] or zs[0]==zs[1] else (0,)
                for order in orders:
                    out=surgery_cost(p,list(xs),list(zs),y,order);count+=1
                    if out is not None and (best is None or out[0]<best[0]):best=out
    if best is None:raise ValueError('No feasible room and staffing policy')
    return *best,count

def surgery_layout(p,t):
    import numpy as np
    ns=p['N_s'];first=t['first'];end=first+ns*(len(t['names'])-first)
    return [np.array([i],dtype=np.int32) if i<first else np.arange(first+(i-first)*ns,first+(i-first+1)*ns,dtype=np.int32) for i in range(len(t['names']))],end

def surgery_rhs(p,item):
    import numpy as np
    name,ss,rhs,terms,dynamic,i=item
    if i is not None:return rhs+np.asarray(p['d'][i])-p['d'][i][0]
    return np.full(p['N_s'] if dynamic else 1,rhs)

def surgical_matrix(p,t):
    import numpy as np
    from scipy import sparse
    ids,nv=surgery_layout(p,t);rows=[];cols=[];coeff=[];rhs=[];sense=[];start=0
    for item in t['groups']:
        vals=surgery_rhs(p,item);row=np.arange(start,start+len(vals),dtype=np.int32);start+=len(vals);rhs.append(vals);sense.append(np.full(len(vals),item[1].encode()))
        for j,c in item[3]:rows.append(row);cols.append(np.broadcast_to(ids[j],row.shape));coeff.append(np.full(len(vals),c))
    mat=sparse.coo_matrix((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv)).tocsc();obj=np.zeros(nv);lb=np.zeros(nv);ub=np.empty(nv);vt=np.empty(nv,'S1')
    for i,idx in enumerate(ids):obj[idx]=t['cost'][i]/(p['N_s'] if i>=t['first'] else 1);lb[idx]=t['lb'][i];ub[idx]=t['ub'][i];vt[idx]=t['vt'][i]
    return mat,np.concatenate(rhs),np.concatenate(sense),obj,lb,ub,vt

def schedule_vector(p,t,values):
    import numpy as np
    first=t['first'];ns=p['N_s'];blocks=[]
    for i,name in enumerate(t['names']):
        family,br=name.split('[');idx=tuple(int(k) for k in br[:-1].split(','));v=values[family][idx if i<first else idx[:-1]];blocks.append(np.asarray(v,dtype=float).reshape(-1))
    return np.concatenate(blocks)

def operating_arrays(data):
    import numpy as np
    if "d" in data:return data
    n=data["N_s"];spec=data["duration_recipe"]
    if type(n) is not int or n<1 or spec["scheme"]!="two_observable_continuous_durations":
        raise ValueError("Invalid duration observation recipe")
    rng=np.random.Generator(np.random.PCG64(spec["seed"]))
    return dict(data,d=np.array([.8+1.2*(rng.permutation(n)+.5)/n for _ in range(2)]))


def operating_pack(v):
    import numpy as np,base64,zlib
    return base64.b64encode(zlib.compress(np.asarray(v,dtype="<f8").view("u1"),3)).decode("ascii")


def operating_unpack(payload,count):
    import numpy as np,base64,zlib
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(payload,validate=True),count*8+1)
    if len(raw)!=count*8 or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Incomplete or trailing surgical schedule")
    return np.frombuffer(raw,dtype="<f8")


def solve_operating_histories(data,build,limit):
    import os,time
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    p=operating_arrays(data);t=surgery_template(p,build)
    opt,plan,policies=surgical_policies(p);n=p["N_s"];duration=np.asarray(p["d"])
    first=1 if plan["u"][1,0]>.5 else 0;later=1-first
    early=plan["S"][first]
    if np.ptp(early)>1.e-9:raise ValueError("An unobserved future duration influenced the first operation start")
    # Keep the second start and every staff and room overtime coordinate.
    # The chosen common plan's two exact sequencing rows supply the bounds.
    lower=np.maximum(plan["s"][later],early+duration[first]-p["M_seq"]*(1-plan["u"][first,later]))
    upper=early-duration[later]+p["M_seq"]*(1-plan["u"][later,first])
    groups=[];costs=[]
    for j,rate in enumerate(p["c_oa"]):
        groups.append((p["t_end"][j]+p["M_anesth"]*(1-plan["x"][first,j]+plan["y"][j]),
                       p["t_end"][j]+p["M_anesth"]*(1-plan["x"][later,j]+plan["y"][j])))
        costs.append(rate)
    for j,rate in enumerate(p["c_or"]):
        groups.append((p["T_end"]+p["M_room"]*(1-plan["z"][first,j]),p["T_end"]+p["M_room"]*(1-plan["z"][later,j])))
        costs.append(rate)
    count=len(groups);I=sparse.eye(n,format="csr");tr=[];lb=[lower];rhs=[]
    for j,(cap1,cap2) in enumerate(groups):
        row=[-I]+[None]*count;row[j+1]=I;tr.append(row)
        lb.append(np.maximum(0.,early+duration[first]-cap1));rhs.append(duration[later]-cap2)
    mat=sparse.bmat(tr,format="csc");del tr,I
    lb=np.concatenate(lb);rhs=np.concatenate(rhs);ub=np.full(lb.size,gp.GRB.INFINITY);ub[:n]=upper
    obj=np.repeat(np.r_[0.,np.asarray(costs)],n)/n
    # Gurobi minimizes expected overtime after the exhaustive first-stage comparison.
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=lb.size,numconstrs=rhs.size,obj=obj,lb=lb,ub=ub,vtype=np.full(lb.size,b"C"),
                          rhs=rhs,sense=np.full(rhs.size,b">"),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-12.);model.optimize()
            if not model.SolCount:raise ValueError("No native operating-room recourse solution")
            v=np.asarray(model.getAttr("X")).reshape(count+1,n)
            counts=dict(variables=model.NumVars,constraints=model.NumConstrs)
            md=dict(raw_status=model.Status,actual_counts=counts,reduced_model=counts,solver_seconds=model.Runtime,
                    returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),host_memory=mem)
    na=len(p["c_oa"])
    plan["O_A"]=v[1:1+na];plan["O_R"]=v[1+na:]
    # Gurobi can select a later equal-cost start. The earliest optimum is a
    # nonanticipative choice even when the second surgery duration is future information.
    plan["S"][later]=lower
    value=float(np.dot(p["c_r"],plan["v"])+np.dot(p["c_a"],plan["y"])+np.dot(costs,v[1:].mean(axis=1)))
    vector=schedule_vector(p,t,plan)
    sol=dict(status="optimal" if abs(value-opt)<1.e-6 else "feasible_not_proven_optimal",objective=value,objective_value=value,
             best_bound=opt,solver_metadata=md,surgery_primal=operating_pack(vector),optimality_certificate=dict(
                policies_evaluated=policies,global_lower_bound=opt,
                method="Enumerate each compatible shared room, staff activation and operation order. Compute earliest feasible starts and minimum nonnegative overtime in every duration history, then solve the selected plan's conditional overtime LP."))
    sol["validation"]=surgery_check(p,sol,build)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    md.update(source_variables=sol["validation"]["variables"],source_constraints=sol["validation"]["constraints"])
    return sol

def surgery_check(p,candidate,build):
    if p.get("surgery_policy_layout")=="observable-first-duration-f64-v1":p=operating_arrays(p)
    import numpy as np
    t=surgery_template(p,build);parts,nv=surgery_layout(p,t);ns=p['N_s'];first=t['first'];report={};rows=0
    if "surgery_primal" in candidate:
        if p.get("surgery_policy_layout")!="observable-first-duration-f64-v1":raise ValueError("Unexpected operating-room schedule encoding")
        raw=operating_unpack(candidate["surgery_primal"],nv)
        pieces=[raw[j:j+1] for j in range(first)]+[raw[first+(j-first)*ns:first+(j-first+1)*ns] for j in range(first,len(t["names"]))]
    elif 'surgical_schedule' in candidate:
        compact=candidate['surgical_schedule'];static=compact['first_stage'];rec=compact['per_sample'];pieces=[np.asarray([static[name]]) for name in t['names'][:first]]+[np.asarray(rec[n.split(',')[0]+']']) for n in t['names'][first:]]
        if any(a.size!=(ns if i>=first else 1) for i,a in enumerate(pieces)):raise ValueError('Missing sample values')
    else:
        v=candidate.get('decision_values',candidate.get('variables'));pieces=[np.asarray([v[n]]) for n in t['names'][:first]]+[np.asarray([v[n.rsplit(',',1)[0]+','+str(i)+']'] for i in range(1,ns+1)]) for n in t['names'][first:]]
    if any(a.ndim!=1 or not np.isfinite(a).all() for a in pieces):raise ValueError('Nonfinite or malformed schedule')
    dom=0.;objective=0.
    for i,a in enumerate(pieces):
        dom=max(dom,float(t['lb'][i]-a.min()),float(a.max()-t['ub'][i]));objective+=t['cost'][i]*float(a.mean());
        if t['vt'][i]=='B':dom=max(dom,float(abs(a-np.rint(a)).max()))
    report['domains']=dom;report['objective']=abs(objective-candidate.get('objective_value',candidate.get('objective')))
    for item in t['groups']:
        name,sign,_,terms,_,_=item;rhs=surgery_rhs(p,item);delta=sum(c*pieces[j] for j,c in terms)-rhs;rows+=len(rhs)
        err=abs(delta) if sign=='=' else delta if sign=='<' else -delta;report[name]=float(err.max(initial=0))
    return dict(passed=bool(max(report.values())<1.e-5),objective_recomputed=objective,variables=nv,constraints=rows,residuals=report,method='original native scheduling row coefficients and independent sample-indexed duration replay')

def solve_surgery_samples(p,build,limit=3600):
    if p.get("surgery_policy_layout")=="observable-first-duration-f64-v1":return solve_operating_histories(p,build,limit)
    import os,time,gurobipy as gp,numpy as np
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));t=surgery_template(p,build);opt,all_values,policies=surgical_policies(p);initial=schedule_vector(p,t,all_values);del all_values
    mat,rhs,sense,c,lb,ub,vt=surgical_matrix(p,t);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,vt,ub,lb
            m.setAttr('Start',m.getVars(),initial);m.Params.BestObjStop=opt+1.e-7;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-30);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else initial
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        ids,_=surgery_layout(p,t);first=t['first'];s=dict(first_stage={n:float(v[i]) for i,n in enumerate(t['names'][:first])},per_sample={n.split(',')[0]+']':v[ids[first+i]].tolist() for i,n in enumerate(t['names'][first:])});obj=float(c@v);delta=abs(obj-opt)
        return dict(status='optimal' if delta<1.e-6 else 'feasible_not_proven_optimal',objective_value=obj,best_bound=opt,mip_gap=delta/max(1.,abs(obj)),solver_metadata=md,surgical_schedule=s,optimality_certificate=dict(policies_evaluated=policies,method='enumerate each on-call team, compatible staff and room assignment and required two-surgery precedence; compute the componentwise earliest start times and minimum overtime in every scenario',objective=opt))
    sol=export(v);sol['validation']=surgery_check(p,sol,build)
    if not sol['validation']['passed']:sol=export(initial);sol['validation']=surgery_check(p,sol,build)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def status_name(code):
    for name in ('LOADED','OPTIMAL','INFEASIBLE','INF_OR_UNBD','UNBOUNDED','CUTOFF','ITERATION_LIMIT','NODE_LIMIT','TIME_LIMIT','SOLUTION_LIMIT','INTERRUPTED','NUMERIC','SUBOPTIMAL','INPROGRESS','USER_OBJ_LIMIT','WORK_LIMIT','MEM_LIMIT'):
        if getattr(GRB, name, None) == code:
            return name
    return 'STATUS_' + str(code)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    start = time.monotonic()
    result = dict(instance_id=None, status='ERROR', objective_value=None, variables={}, runtime_seconds=None, mip_gap=None,
                  solver_metadata={'raw_status': None, 'status_rechecks': [], 'diagnostics_skipped': [],
                                   'formulation_choice': 'Complete final directly solvable finite-sample MILP; experimental use not established; literal Cartesian products retained.'}, error=None)
    md = result['solver_metadata']
    m = None
    def remaining():
        return max(0.0, args.time_limit - (time.monotonic()-start) - 0.15)
    def alarm_handler(signum, frame):
        raise TimeoutError('Total execution budget exhausted')
    try:
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be finite and positive')
        if hasattr(signal, 'setitimer'):
            signal.signal(signal.SIGALRM, alarm_handler)
            signal.setitimer(signal.ITIMER_REAL, args.time_limit + 1.0)
        with open(args.instance, encoding='utf-8') as f:
            p = json.load(f)
        result['instance_id'] = field(p, 'metadata.instance_id')
        validate(p)
        if p.get('expanded_duration_samples'):
            result = dict(status='VALIDATED',objective_value=None) if args.validate_only else solve_surgery_samples(p,build,remaining())
            return
        m, families = build(p)
        md['gurobi_version'] = list(gp.gurobi.version())
        md['index_labels'] = p['sets']
        md['variable_indexing'] = 'Set positions are zero-based; sample indices are one-based. Variable dictionaries use Gurobi variable names.'
        md['coefficient_statistics'] = {}
        for attr in ('NumVars','NumConstrs','NumNZs','NumBinVars','MinCoeff','MaxCoeff','MinObjCoeff','MaxObjCoeff','MinRHS','MaxRHS','MinBound','MaxBound','ObjCon'):
            try:
                value = m.getAttr(attr)
                if math.isfinite(value):
                    md['coefficient_statistics'][attr] = value
            except (gp.GurobiError, AttributeError):
                pass
        warnings = []
        md['numerical_warnings'] = warnings
        def callback(model, where):
            if where == GRB.Callback.MESSAGE:
                message = model.cbGet(GRB.Callback.MSG_STRING).strip()
                if any(t in message.lower() for t in ('warning', 'numerical', 'large matrix', 'large rhs', 'large bounds')):
                    warnings.append(message)
            if remaining() <= 0:
                model.terminate()
        try:
            m.Params.InfUnbdInfo = 1
        except gp.GurobiError as e:
            md['inf_unbd_info_error'] = str(e)
        m.Params.TimeLimit = remaining()
        if args.validate_only:
            result['status'] = 'VALIDATED'
            md['raw_status'] = int(m.Status)
        else:
            m.optimize(callback)
            md['raw_status'] = int(m.Status)
            if m.Status == GRB.INF_OR_UNBD:
                md['initial_status'] = {'raw_status': int(m.Status), 'status': status_name(m.Status)}
                if remaining() > 0.1:
                    m.Params.DualReductions = 0
                    m.reset()
                    budget = remaining()
                    m.Params.TimeLimit = budget
                    m.optimize(callback)
                    md['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': budget}, 'raw_status': int(m.Status), 'status': status_name(m.Status), 'incumbent_found': m.SolCount > 0})
                else:
                    md['diagnostics_skipped'].append('INF_OR_UNBD recheck: budget exhausted')
            md['raw_status'] = int(m.Status)
            result['status'] = status_name(m.Status)
            md['sol_count'] = int(m.SolCount)
            if m.SolCount > 0:
                result['objective_value'] = m.ObjVal
                result['variables'] = {name: {var.VarName: var.X for var in fam.values()} for name, fam in families.items()}
                for attr, key in (('MIPGap','mip_gap'), ('ConstrVio','constr_vio'), ('BoundVio','bound_vio'), ('IntVio','int_vio')):
                    try:
                        value = m.getAttr(attr)
                        if math.isfinite(value):
                            if key == 'mip_gap':
                                result[key] = value
                            else:
                                md[key] = value
                    except (gp.GurobiError, AttributeError):
                        pass
            if m.Status == GRB.INFEASIBLE:
                if remaining() > 0.2:
                    try:
                        m.Params.TimeLimit = remaining()
                        m.computeIIS(callback)
                        md['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]
                        md['iis_bounds'] = [{'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]
                        md['iis_minimal'] = bool(m.IISMinimal)
                    except Exception as e:
                        md['iis_error'] = str(e)
                else:
                    md['diagnostics_skipped'].append('IIS: budget exhausted')
    except Exception as e:
        result['status'] = 'ERROR'
        result['error'] = str(e)
        if m is not None:
            try:
                md['raw_status'] = int(m.Status)
            except Exception:
                pass
    finally:
        if hasattr(signal, 'setitimer'):
            signal.setitimer(signal.ITIMER_REAL, 0)
        result['runtime_seconds'] = time.monotonic()-start
        with open(args.output, 'w', encoding='utf-8') as f:
            json.dump(result, f, indent=2, allow_nan=False)
            f.write('\n')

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

def solve(p,time_limit=3600):
    validate(p)
    if p.get('expanded_duration_samples'):
        return solve_surgery_samples(p,build,time_limit)
    m,families=build(p)
    m.Params.TimeLimit=3600
    m.Params.OutputFlag=1
    m.optimize()
    if m.Status==GRB.INF_OR_UNBD:
        m.Params.DualReductions=0
        m.reset();m.optimize()
    result={"status":status_name(m.Status),"objective_value":m.ObjVal if m.SolCount else None,
      "best_bound":m.ObjBound if m.IsMIP else None,"mip_gap":m.MIPGap if m.SolCount and m.IsMIP else None,
      "validation":_audit_model(m),"runtime_seconds":m.Runtime,
      "input_dimensions":{k:len(v) for k,v in p['sets'].items()},
      "data_limitation":"All current supplied instances have I empty; result is resource activation, not a nonempty surgery schedule." if not p['sets']['I'] else None}
    if not p['sets']['I'] and all(c>=0 for c in p['c_oa']+p['c_or']) and m.SolCount:
        value=sum(min(0,c) for c in p['c_r'])+sum(min(0,c)*w for c,w in zip(p['c_a'],p['w']))
        result['independent_analytic_optimum']=value
        result['independent_objective_error']=abs(value-m.ObjVal)
    return result

if __name__ == '__main__':
    main()
