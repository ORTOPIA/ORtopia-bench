from __future__ import annotations
import math
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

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

"""Single-exposure menu matching with the original integer utility calibration."""
def menu_arrays(d):
    import numpy as np
    D=list(d['D']);O=list(d['O']);n=len(D);o=len(O);dec=np.array([d['u_decline'][i] for i in D],dtype=float);U=np.array([[d['u_do'][i][k] for k in O] for i in D],dtype=float)
    if o!=2*n or d['b']!=2 or d['a']!=1 or len(set(D))!=n or len(set(O))!=o or dec.min()<=0 or not np.isfinite(dec).all() or not np.isfinite(U).all() or U.min()<0 or U.max()>12 or (U!=np.rint(U)).any():raise ValueError('Incompatible single-exposure integral-utility instance')
    return D,O,U,dec

def menu_layout(p):
    import numpy as np
    D,O,U,decl=p;n=len(D);o=len(O);K=int(np.max(np.partition(U,-2,axis=1)[:,-2:].sum(axis=1)))+1;off=0;ix={}
    for name,shape in [('x',(n,o)),('p',(n,o)),('z',(n,)),('q',(n,o)),('t',(n,)),('F',(n,K)),('total',(1,))]:
        size=int(np.prod(shape));ix[name]=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size
    return ix,off

def menu_from_choices(p,ix,selection):
    import numpy as np
    D,O,U,dec=p;n=len(D);o=len(O);res=np.zeros(ix['total'][0]+1);nz=np.arange(n);sum_u=(selection*U).sum(axis=1);z=dec+sum_u;pr=selection*U/z[:,None];res[ix['x']]=selection;res[ix['z']]=z;res[ix['p']]=pr;res[ix['q']]=np.cumprod(1-pr,axis=0);res[ix['F'][nz,sum_u.astype(int)]]=1;res[ix['t']]=1/z;res[ix['total']]=np.sum(1-res[ix['q'][-1]]);return res

def menu_check(data,sol):
    import numpy as np
    p=menu_arrays(data);D,O,U,dec=p;n=len(D);o=len(O);choices=sol.get('menus');xs=None
    if choices is not None:
        if set(choices)!=set(D):raise ValueError('Invalid driver coverage')
        oid={k:i for i,k in enumerate(O)};xs=np.zeros((n,o))
        for i,driver in enumerate(D):
            menu=choices[driver]
            if len(set(menu))!=len(menu):raise ValueError('Repeated order in driver menu')
            xs[i,[oid[k] for k in menu]]=1
    names=sol.get('decision_values',sol.get('variables'));nv=3*n*o+n
    if names is not None:
        if not isinstance(names,dict) or len(names)!=nv:raise ValueError('Invalid full menu point')
        x=np.array([[names[f'x[{i},{k}]'] for k in O] for i in D]);pr=np.array([[names[f'p[{i},{k}]'] for k in O] for i in D]);z=np.array([names[f'Z[{i}]'] for i in D]);q=np.array([[names[f'unselected[{k},{i}]'] for k in O] for i in range(n)])
    else:
        if xs is None:raise ValueError('Missing menu assignment')
        x=xs;z=dec+(U*x).sum(axis=1);pr=U*x/z[:,None];q=np.cumprod(1-pr,axis=0)
    if not all(np.isfinite(v).all() for v in (x,pr,z,q)):raise ValueError('Nonfinite menu decision')
    rep={};rows=0
    def add(k,v):
        nonlocal rows
        a=np.asarray(v);rep[k]=float(a.max(initial=0));rows+=a.size
    add('driver menus',x.sum(axis=1)-2);add('denominators',abs(z-dec-(U*x).sum(axis=1)));add('probability products',abs(pr*z[:,None]-U*x));add('order exposure',x.sum(axis=0)-1);add('unselected recurrence',abs(q[0]-(1-pr[0])));add('unselected recurrence subsequent',abs(q[1:]-q[:-1]*(1-pr[1:])));dom=max(0.,-x.min(),x.max()-1,abs(x-np.rint(x)).max(),-pr.min(),pr.max()-1,-q.min(),q.max()-1,(dec-z).max(),(z-dec-U.sum(axis=1)).max());rep['domains']=float(dom);matched=1-q[-1];obj=float(matched.sum());rep['objective']=abs(obj-sol['objective_value'])
    if xs is not None:rep['menu_view']=float(abs(xs-x).max())
    if 'selection_probabilities' in sol:
        view=sol['selection_probabilities'];s=np.array([[view[i][k] for k in O] for i in D]);rep['probability_view']=float(abs(s-pr).max())
    if 'order_match_probabilities' in sol:rep['order_view']=float(abs(np.array([sol['order_match_probabilities'][k] for k in O])-matched).max())
    return dict(passed=bool(max(rep.values())<=1.e-5),variables=nv,constraints=rows,objective_recomputed=obj,residuals=rep,method='Original menu and exposure rules, probability products and prefix nonselection equations for every driver and order')

def menu_matrix(parts,ix,nv,bound):
    import numpy as np
    from scipy import sparse
    D,O,U,dec=parts;n,o=U.shape;x,p,z,q,t,F,total=(ix[k] for k in ('x','p','z','q','t','F','total'));K=F.shape[1];levels=np.arange(K);rr=[];cc=[];vals=[];rhs=[];sense=[];start=0
    def term(row,col,val):
        r,c,v=np.broadcast_arrays(row,col,val);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vals.append(v.astype(float,copy=False).ravel())
    def add(shape,ss,v,*terms):
        nonlocal start
        size=int(np.prod(shape));row=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for c,w in terms:term(row,c,w)
        rhs.append(np.broadcast_to(v,shape).astype(float).ravel());sense.append(np.full(size,ss));return row
    r=add((n,),b'<',2);term(r[:,None],x,1);r=add((n,),b'=',dec,(z,1));term(r[:,None],x,-U);r=add((o,),b'<',1);term(r[None,:],x,1);r=add((n,),b'=',1);term(r[:,None],F,1);r=add((n,),b'=',dec,(z,1));term(r[:,None],F,-levels);r=add((n,),b'=',0,(t,1));term(r[:,None],F,-1/(dec[:,None]+levels));i,j=np.nonzero(U);shape=i.shape;ij=(i,j);M=U[ij]/dec[i];add(shape,b'<',0,(p[ij],1),(t[i],-U[ij]));add(shape,b'<',0,(p[ij],1),(x[ij],-M));add(shape,b'>',-M,(p[ij],1),(t[i],-U[ij]),(x[ij],-M));zero=p[U==0];add(zero.shape,b'=',0,(zero,1));add((o,),b'=',1,(q[0],1),(p[0],1));add((n-1,o),b'=',0,(q[1:],1),(p[1:],1),(q[:-1],-1));r=add((1,),b'=',o,(total,1));term(r,q[-1],1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rr),np.concatenate(cc))),shape=(start,nv)).tocsc();mat.eliminate_zeros();ub=np.ones(nv);lb=np.zeros(nv);lb[z]=dec;ub[z]=dec+U.sum(axis=1);ub[t]=1/dec;ub[total]=bound+(1e-9*(1+bound));vt=np.full(nv,b'C');vt[x]=vt[F]=b'B';obj=np.zeros(nv);obj[total]=1;return mat,np.concatenate(rhs),np.concatenate(sense),obj,lb,ub,vt

def solve_single_exposure(data,limit=3600):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));p=menu_arrays(data);D,O,U,dec=p;n,o=U.shape;ix,nv=menu_layout(p);selection=np.zeros((n,o));selection[np.repeat(np.arange(n),2),np.arange(o)]=1;ini=menu_from_choices(p,ix,selection);top=np.partition(U,-2,axis=1)[:,-2:].sum(axis=1);bound=float((top/(top+dec)).sum());mat,rhs,sense,c,lb,ub,vt=menu_matrix(p,ix,nv,bound);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,modelsense=-1,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',ini);m.Params.BestObjStop=bound-1.e-7
            if abs(ini[ix['total']][0]-bound)<1e-7:m.Params.Presolve=0
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else ini;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        obj=float(v[ix['total']][0]);x=v[ix['x']];return dict(status='optimal' if abs(obj-bound)<1e-6 or (native and md['raw_status']==2 and v is not ini) else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1.,abs(obj)),solver_metadata=md,menus={label:[O[j] for j in np.flatnonzero(x[i]>.5)] for i,label in enumerate(D)},order_match_probabilities=dict(zip(O,(1-v[ix['q'][-1]]).tolist())),optimality_certificate=dict(upper_bound=bound,method='Single exposure makes expected matches additive over drivers. Each driver acceptance is increasing in total offered utility, which is bounded by the two most attractive orders. A feasible disjoint set of top-two menus attains that bound on calibrated inputs.'))
    sol=export(v);sol['validation']=menu_check(data,sol)
    if not sol['validation']['passed']:sol=export(ini);sol['validation']=menu_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def solve(data):
    if data.get("single_exposure"):return solve_single_exposure(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    D=unique([d["id"] if isinstance(d,dict) else d for d in data["D"]],"D")
    O=unique([o["id"] if isinstance(o,dict) else o for o in data["O"]],"O")
    a=min(len(D),number(data["a"],"a",1,integer=True))
    b=min(len(O),number(data["b"],"b",1,integer=True))
    if "u_do" not in data or "u_decline" not in data:
        raise ValueError("Core model requires calibrated u_do and positive u_decline; location/fare alone do not determine them")
    u={(d,o):number(data["u_do"][d][o],"u_do",0) for d in D for o in O}
    decline={d:number(data["u_decline"][d],"u_decline",0,strict=True) for d in D}
    model=gp.Model("P0111_menu_matching");model.Params.OutputFlag=0;model.Params.NonConvex=2
    x=model.addVars(D,O,vtype=GRB.BINARY,name="x")
    p=model.addVars(D,O,lb=0,ub=1,name="p")
    z={d:model.addVar(lb=decline[d],ub=decline[d]+sum(u[d,o] for o in O),name=f"Z[{d}]") for d in D}
    for d in D:
        model.addConstr(gp.quicksum(x[d,o] for o in O)<=b,name=f"7[{d}]")
        model.addConstr(z[d]==decline[d]+gp.quicksum(u[d,o]*x[d,o] for o in O))
        for o in O:model.addQConstr(p[d,o]*z[d]==u[d,o]*x[d,o],name=f"prob[{d},{o}]")
    final={}
    for o in O:
        model.addConstr(gp.quicksum(x[d,o] for d in D)<=a,name=f"6[{o}]")
        previous=1
        for i,d in enumerate(D):
            q=model.addVar(lb=0,ub=1,name=f"unselected[{o},{i}]")
            model.addQConstr(q==previous*(1-p[d,o]))
            previous=q
        final[o]=previous
    model.setObjective(gp.quicksum(1-final[o] for o in O),GRB.MAXIMIZE)
    checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        menus={d:[o for o in O if x[d,o].X>0.5] for d in D}
        probabilities={d:{o:(u[d,o]/(decline[d]+sum(u[d,j] for j in menus[d])) if o in menus[d] else 0) for o in O} for d in D}
        matched={o:1-math.prod(1-probabilities[d][o] for d in D) for o in O}
        obj=sum(matched.values())
        result.update(menus=menus,selection_probabilities=probabilities,order_match_probabilities=matched)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<=1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
