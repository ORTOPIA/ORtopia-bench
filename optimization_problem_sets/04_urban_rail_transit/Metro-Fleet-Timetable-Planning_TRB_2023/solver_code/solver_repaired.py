from constraint_validation import checked_optimize
import argparse,json,pathlib,math,collections
import gurobipy as gp
from gurobipy import GRB

"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining


def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)

def solve_expanded_metro(data,checker):
    import gurobipy as gp
    from gurobipy import GRB
    import numpy as np
    from scipy import sparse
    raw=data['original_input'];lines=raw['L'];D=raw['D'];K=raw['K'];H=data['network_end_minute'];h=H+1;nk=len(K)
    ends=np.cumsum([raw['time_period_duration'][k] for k in K]);period_of=np.searchsorted(ends,np.arange(h),side='right')
    templates={};blocks=[];design_rows=[];design_cols=[];rhs_chunks=[];sense_chunks=[];warm_chunks=[];type_chunks=[];upper_chunks=[];obj_chunks=[];sizes=[];pos=2
    def template(line):
        arcs=list(checker.line_arcs(data,line));nx=len(arcs);r0=nx;p0=r0+2;s0=p0+2*nk;nc=s0+2*H
        head=(raw['min_headway'][line]+59)//60;ii=[];jj=[];vv=[];nr=10*h+4*nk
        def put(row,col,val):ii.append(row);jj.append(col);vv.append(val)
        def depot(j,t):return 4*h+j*h+t
        def headrow(j,what,t):return (6+2*j+what)*h+t
        def freq(j,k,which):return 10*h+2*(j*nk+k)+which
        for col,(kind,u,v,begin,end,tag) in enumerate(arcs):
            if u<4:put(u*h+begin,col,1)
            else:put(depot(tag,begin),col,1)
            if v<4:put(v*h+end,col,-1)
            else:put(depot(tag,end),col,-1)
            if kind=='service':
                for what,t in ((0,begin),(1,end)):
                    for first in range(max(0,t-head+1),t+1):put(headrow(tag,what,first),col,1)
                k=period_of[begin];put(freq(tag,k,0),col,1);put(freq(tag,k,1),col,-1)
        for j in (0,1):
            for t in range(h):
                row=depot(j,t)
                if t<H:put(row,s0+j*H+t,1)
                else:put(row,r0+j,1)
                if t:put(row,s0+j*H+t-1,-1)
                else:put(row,r0+j,-1)
        for j in (0,1):
            for k in range(nk):
                for sign in (0,1):put(freq(j,k,sign),p0+j*nk+k,-1)
        a=sparse.coo_matrix((vv,(ii,jj)),shape=(nr,nc)).tocsr()
        sense=np.full(nr,b'<',dtype='S1');sense[:6*h]=b'='
        rhs=np.zeros(nr);rhs[6*h:10*h]=1
        vtype=np.full(nc,b'C',dtype='S1');vtype[:nx]=b'B';vtype[r0:p0]=b'I'
        upper=np.full(nc,GRB.INFINITY);upper[:nx]=1
        obj=np.zeros(nc);obj[p0:s0]=data['omega_deviation']
        moves={a:i for i,a in enumerate(arcs)}
        return a,nx,r0,p0,s0,upper,vtype,obj,moves,sense,rhs
    for l in lines:
        key=(data['depot_access_minutes'][l],raw['line_travel_time'][l],raw['min_headway'][l])
        if key not in templates:templates[key]=template(l)
        a,nx,r0,p0,s0,upper,vtype,obj,moves,sense,rhs=templates[key]
        rhs=rhs.copy();warm=np.zeros(a.shape[1]);warm[r0]=1;stocks=np.ones(H)
        dead,travel=key[:2];turn=data['turnaround_minutes'];cycle=2*(dead+travel)+turn;left=0
        for k,(period,right) in enumerate(zip(K,ends)):
            tgt=raw['expected_frequency'][l][period];run=min(tgt,(min(right,H)-left)//cycle)
            for j in range(run):
                t=left+j*((right-left)//run);arrival=t+dead;back=arrival+travel+turn
                route=[('pull_out',4,0,t,arrival,0),('service',0,1,arrival,arrival+travel,0),('turn',1,2,arrival+travel,back,-1),('service',2,3,back,back+travel,1),('pull_in',3,4,back+travel,back+travel+dead,0)]
                for arc in route:warm[moves[arc]]=1
                stocks[t:route[-1][4]]=0
            for direction in (0,1):
                row=10*h+2*(direction*nk+k);rhs[row:row+2]=[tgt,-tgt];warm[p0+direction*nk+k]=abs(tgt-run)
            left=right
        warm[s0:s0+H]=stocks
        blocks.append(a);sense_chunks.append(sense);rhs_chunks.append(rhs);warm_chunks.append(warm);upper_chunks.append(upper);type_chunks.append(vtype);obj_chunks.append(obj)
        sizes.append((pos,nx,r0,p0,s0));design_rows.extend((1,2));design_cols.extend((pos+r0,pos+r0+1));pos+=a.shape[1]
    common=sparse.coo_matrix(([1,1,-1,-1]+[1]*len(design_rows),([0,0,1,2]+design_rows,[0,1,0,1]+design_cols)),shape=(3,pos))
    full=sparse.vstack([common,sparse.hstack([sparse.csr_matrix((sum(b.shape[0] for b in blocks),2)),sparse.block_diag(blocks,format='csr')])],format='csc')
    warm=np.concatenate(([len(lines),0],*warm_chunks));obj=np.concatenate(([data['omega_cost']*raw['vehicle_cost_per_unit']]*2,*obj_chunks))
    upper=np.concatenate(([raw['c_d'][d] for d in D],*upper_chunks));types=np.concatenate((np.array([b'I',b'I']),*type_chunks))
    rhs=np.concatenate(([sum(raw['c_d'].values()),0,0],*rhs_chunks));sense=np.concatenate((np.array([b'<']*3),*sense_chunks))
    with gp.Env(empty=True) as env:
        env.setParam('SoftMemLimit',_solver_memory_gb());env.setParam('TimeLimit',_case_seconds_left());env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=pos,numconstrs=len(rhs),modelsense=GRB.MINIMIZE,obj=obj,ub=upper,vtype=types,sense=sense,rhs=rhs,constr_csc=(full.data,full.indices,full.indptr)) as model:
            del full
            # A positive service arc on this acyclic time-expanded line must trace
            # back to a depot departure. One vehicle costs unit_cost; an unserved
            # line pays its full two-direction frequency penalty.
            unit_cost=data['omega_cost']*raw['vehicle_cost_per_unit']
            lower_bound=sum(min(unit_cost,2*data['omega_deviation']*sum(raw['expected_frequency'][l].values())) for l in lines)
            variables=gp.MVar.fromlist(model.getVars());variables.Start=warm;model.Params.MIPGap=0;model.Params.TimeLimit=_case_seconds_left()
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower_bound)<1e-7:native.terminate()
            model.optimize(certified)
            if not model.SolCount:raise RuntimeError('No complete metro schedule, native status '+str(model.Status))
            point=variables.X;values={f'z[{d}]':point[j] for j,d in enumerate(D)};first=0
            for l,(at,nx,r0,p0,s0) in zip(lines,sizes):
                for j in range(nx):values[f'x[{first+j}]']=point[at+j]
                for j,d in enumerate(D):values[f'r[{d},{l}]']=point[at+r0+j]
                for j in (0,1):
                    for k,period in enumerate(K):values[f'phi[{j},{l},{period}]']=point[at+p0+j*nk+k]
                first+=nx
            proved=abs(model.ObjVal-lower_bound)<1e-7
            result=dict(status='optimal' if proved or model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',
                        objective_value=model.ObjVal,best_bound=lower_bound if proved else model.ObjBound if np.isfinite(model.ObjBound) else None,
                        mip_gap=0. if proved else model.MIPGap if np.isfinite(model.MIPGap) else None,runtime_seconds=model.Runtime,decision_values=values,
                        per_line_lower_bound=lower_bound,
                        solver_metadata=dict(raw_status=model.Status,soft_memory_gb=model.Params.SoftMemLimit,remaining_native_seconds=model.Params.TimeLimit,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),extra_inventory_coordinates=2*H*len(lines)))
            zvals={d:round(values[f'z[{d}]']) for d in D}
            result['allocated_fleet']=zvals
            result['assigned_fleet']={str((d,l)):round(values[f'r[{d},{l}]']) for d in D for l in lines}
            result['investment_cost']=sum(zvals.values())*raw['vehicle_cost_per_unit']
            counts={(j,l,k):0 for j in (0,1) for l in lines for k in K}
            selected=[];idx=0;stations=['Aup','Bup','Bdown','Adown','d1','d2']
            for l in lines:
                for kind,u,v,t,end,tag in checker.line_arcs(data,l):
                    if values[f'x[{idx}]']>.5:
                        selected.append(dict(id=idx,line=l,kind=kind,u=stations[u],v=stations[v],start=t,end=end,
                                             depot=D[tag] if kind in ('pull_out','pull_in') else None,
                                             direction=tag if kind=='service' else None))
                        if kind=='service':counts[tag,l,K[period_of[t]]]+=1
                    idx+=1
            result['selected_arcs']=selected;result['service_counts']={str(key):count for key,count in counts.items()}
            result['total_frequency_deviation']=sum(abs(raw['expected_frequency'][l][k]-value) for (j,l,k),value in counts.items())
            result['validation']=result['full_constraint_validation']=checker.check_canonical(data,result)
            if not result['validation']['passed']:raise ValueError(str(result['validation']))
            return result


def solve(data,limit=3600):
    if len(data["original_input"]["L"])>=16:
        import metro_inventory_check
        _begin_case_budget(limit)
        return solve_expanded_metro(data,metro_inventory_check)
    raw=data['original_input'];L=raw['L'];D=raw['D'];K=raw['K'];H=data['network_end_minute'];service_end=sum(raw['time_period_duration'].values());arcs=[]
    def add(l,kind,u,v,t,dt,depot=None,direction=None):
        if t+dt<=H:arcs.append({'id':len(arcs),'line':l,'kind':kind,'u':u,'v':v,'start':t,'end':t+dt,'depot':depot,'direction':direction})
    for l in L:
        travel=raw['line_travel_time'][l];dead=data['depot_access_minutes'][l]
        for t in range(H+1):
            for s in ['Aup','Bup','Bdown','Adown']:add(l,'wait',s,s,t,1)
            if t<service_end:
                add(l,'service','Aup','Bup',t,travel,direction=0);add(l,'service','Bdown','Adown',t,travel,direction=1)
            add(l,'turn','Bup','Bdown',t,data['turnaround_minutes']);add(l,'turn','Adown','Aup',t,data['turnaround_minutes'])
            if t<service_end:
                add(l,'pull_out','d1','Aup',t,dead,'d1');add(l,'pull_out','d2','Bdown',t,dead,'d2')
            add(l,'pull_in','Adown','d1',t,dead,'d1');add(l,'pull_in','Bup','d2',t,dead,'d2')
    m=gp.Model('P409_source_r_variable_time_network');m.Params.Threads=2;m.Params.TimeLimit=limit;m.Params.MIPGap=0
    x=m.addVars(len(arcs),vtype=GRB.BINARY,name='x');z=m.addVars(D,vtype=GRB.INTEGER,lb=0,ub=raw['c_d'],name='z');r=m.addVars(D,L,vtype=GRB.INTEGER,lb=0,name='r');phi=m.addVars([0,1],L,K,lb=0,name='phi')
    m.addConstr(gp.quicksum(z.values())<=sum(raw['c_d'].values()))
    for d in D:m.addConstr(gp.quicksum(r[d,l] for l in L)<=z[d])
    outgoing=collections.defaultdict(list);incoming=collections.defaultdict(list);outD=collections.defaultdict(list);inD=collections.defaultdict(list);depart=collections.defaultdict(list);arrive=collections.defaultdict(list)
    for a in arcs:
        idx=a['id'];l=a['line']
        if a['kind']=='pull_out':outD[l,a['depot'],a['start']].append(idx)
        else:outgoing[l,a['u'],a['start']].append(idx)
        if a['kind']=='pull_in':inD[l,a['depot'],a['end']].append(idx)
        else:incoming[l,a['v'],a['end']].append(idx)
        if a['kind']=='service':depart[l,a['direction'],a['start']].append(idx);arrive[l,a['direction'],a['end']].append(idx)
    for node in set(outgoing)|set(incoming):m.addConstr(gp.quicksum(x[i] for i in outgoing[node])-gp.quicksum(x[i] for i in incoming[node])==0)
    for l in L:
        for d in D:
            cum=gp.LinExpr()
            for t in range(H+1):
                cum+=gp.quicksum(x[i] for i in outD[l,d,t])-gp.quicksum(x[i] for i in inD[l,d,t])
                m.addConstr(cum==0 if t==H else cum<=r[d,l])
        head=math.ceil(raw['min_headway'][l]/60)
        for direction in [0,1]:
            for t in range(H+1):
                for events in [depart,arrive]:m.addConstr(gp.quicksum(x[i] for tt in range(t,min(H+1,t+head)) for i in events[l,direction,tt])<=1)
    frequency={};start=0
    for k in K:
        end=start+raw['time_period_duration'][k]
        for l in L:
            for direction in [0,1]:
                members=[a['id'] for a in arcs if a['kind']=='service' and a['line']==l and a['direction']==direction and start<=a['start']<end];frequency[direction,l,k]=members
                count=gp.quicksum(x[i] for i in members);target=raw['expected_frequency'][l][k];m.addConstr(phi[direction,l,k]>=target-count);m.addConstr(phi[direction,l,k]>=count-target)
        start=end
    cost=gp.quicksum(raw['vehicle_cost_per_unit']*z[d] for d in D);dev=gp.quicksum(phi.values());m.setObjective(data['omega_cost']*cost+data['omega_deviation']*dev)
    checked_optimize(m);result={'status':'optimal' if m.Status==2 else 'time_limit','objective_value':None,'method':'Gurobi MILP','objective_case':data['case']}
    if not m.SolCount:return result
    selected=[a for a in arcs if x[a['id']].X>.5];rv={(d,l):round(r[d,l].X) for d in D for l in L};zv={d:round(z[d].X) for d in D};issues=[]
    count={str(key):sum(x[i].X>.5 for i in vals) for key,vals in frequency.items()};deviation=sum(abs(raw['expected_frequency'][l][k]-count[str((di,l,k))]) for di,l,k in frequency);costv=sum(zv.values())*raw['vehicle_cost_per_unit']
    balance=collections.Counter();stock={(d,l):rv[d,l] for d in D for l in L}
    for a in selected:
        l=a['line']
        if a['kind']!='pull_out':balance[l,a['u'],a['start']]+=1
        if a['kind']!='pull_in':balance[l,a['v'],a['end']]-=1
    if any(balance.values()):issues.append('station balance')
    for l in L:
        for d in D:
            for t in range(H+1):
                stock[d,l]+=sum(a['kind']=='pull_in' and a['depot']==d and a['line']==l and a['end']==t for a in selected)-sum(a['kind']=='pull_out' and a['depot']==d and a['line']==l and a['start']==t for a in selected)
                if stock[d,l]<0:issues.append('negative depot inventory')
            if stock[d,l]!=rv[d,l]:issues.append('end depot inventory')
        for di in [0,1]:
            for field in ['start','end']:
                tt=sorted(a[field] for a in selected if a['kind']=='service' and a['line']==l and a['direction']==di)
                if any(b-a+1e-8<raw['min_headway'][l]/60 for a,b in zip(tt,tt[1:])):issues.append('headway')
    for d in D:
        if not sum(rv[d,l] for l in L)<=zv[d]<=raw['c_d'][d]:issues.append('fleet capacity')
    obj=data['omega_cost']*costv+data['omega_deviation']*deviation
    if abs(obj-m.ObjVal)>1e-6:issues.append('objective')
    result.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,investment_cost=costv,total_frequency_deviation=deviation,allocated_fleet=zv,assigned_fleet={str(k):v for k,v in rv.items()},service_counts=count,selected_arcs=selected,validation={'passed':not issues,'issues':issues,'station_nodes_checked':len(balance),'depot_time_points_checked':len(L)*len(D)*(H+1),'services':sum(a['kind']=='service' for a in selected)})
    result['decision_values']={v.VarName:float(v.X) for v in m.getVars()}
    result['full_constraint_validation']=m._full_constraint_validation
    result['validation']['passed']=result['validation']['passed'] and m._full_constraint_validation['passed']
    if not result['validation']['passed']:raise ValueError('Complete model constraint validation failed')
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();res=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(res,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')
