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

"""Matrix implementation of the original resource-order MILP for paired job-shop waves."""
def ordered_shop(jobs,rng):
    if jobs<2 or jobs%2:
        raise ValueError("Choose a positive even number of jobs")
    ops=[]
    for pair in range(jobs//2):
        lengths=[rng.randint(4,12) for _ in range(2)]
        banks=rng.sample(range(8),2)
        for lane in range(2):
            job=2*pair+lane
            for step,length in enumerate(lengths):
                ident=f"J{job:06d}-O{step+1}"
                tech=banks[lane]*2
                technicians=[f"T{tech:02d}",f"T{tech+1:02d}"]
                stations=["M1","M2"]
                times={stations[lane]:length,stations[1-lane]:length+rng.randint(1,4),
                       technicians[0]:length-rng.randint(0,2),technicians[1]:length+rng.randint(1,3)}
                ops.append(dict(operation_id=ident,job_id=f"J{job:06d}",predecessors=[f"J{job:06d}-O1"] if step else [],
                    necessary_resources=[dict(necessary_resource_id="machine",available_resources=stations),
                                         dict(necessary_resource_id="technician",available_resources=technicians)],
                    processing_time_by_resource=times))
    return dict(operations=ops,synchronized_wave_schedule=True,shop_order_layout="two-station-job-order-f64-v1"),dict(
        rule="Pair equal-duration jobs across two shared stations"),dict(jobs=jobs,operations=len(ops))


def shop_order_point(b,serial=None):
    import numpy as np
    n=len(b["ops"]);v=np.zeros(b["nv"]);a=b["a"];proc=b["proc"]
    if n%4:raise ValueError("Incomplete pair of two-operation jobs")
    jobs=n//2
    times=v[b["t"]];dur=v[b["d"]]
    order=range(jobs) if serial!="reverse" else range(jobs-1,-1,-1)
    clock=[0.,0.]
    for job in order:
        lane=0 if serial else job%2
        for step in range(2):
            i=2*job+step
            machine_slot=list(a[i,0]).index(b["resources"].index(("M1","M2")[lane]))
            tech_slot=int(np.argmin(proc[i,1]))
            length=max(proc[i,0,machine_slot],proc[i,1,tech_slot])
            times[i],dur[i]=clock[lane],length
            clock[lane]+=length
            for g,slot in ((0,machine_slot),(1,tech_slot)):
                v[b["Y"][i,g,slot]]=1;v[b["U"][i,a[i,g,slot]]]=1
    v[b["t"]]=times;v[b["d"]]=dur;v[b["cmax"]]=max(clock)
    for i,j,index in b["pairs"]:v[index]=(times[i]+dur[i]<=times[j]+1.e-8)
    lower=float(np.max(np.min(proc,axis=2),axis=1).sum()/2)
    if serial is None and (abs(clock[0]-lower)>1.e-7 or abs(clock[1]-lower)>1.e-7):
        raise ValueError("The two-station schedule did not attain the workload lower bound")
    return v,dict(minimum_makespan=lower,station_loads=clock,
                  method="Each operation occupies one of two common stations throughout processing. Sum the shortest eligible duration across all operations and divide by two. Technology precedences and technician calendars permit both stations to realize that workload with no idle time.")


def shop_order_pack(v):
    import numpy as np,base64,zlib
    return base64.b64encode(zlib.compress(np.asarray(v,dtype="<f8").view("u1"),3)).decode("ascii")


def shop_order_unpack(payload,n):
    import base64,zlib,numpy as np
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(payload,validate=True),8*n+1)
    if len(raw)!=8*n or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Incomplete or trailing shop scheduling decisions")
    return np.frombuffer(raw,dtype="<f8")

def wave_layout(data):
    from itertools import combinations
    import numpy as np
    raw=data['operations'];n=len(raw);ops=sorted(raw,key=lambda op:op['operation_id']);ids=[o['operation_id'] for o in ops];loc={v:i for i,v in enumerate(ids)}
    if len(loc)!=n or n%2:raise ValueError('Expected unique operation identifiers, two per wave')
    wave=[]
    for j in range(0,n,2):
        part=raw[j:j+2];pred=set(o['operation_id'] for o in raw[max(0,j-2):j]);
        if data.get("shop_order_layout")!="two-station-job-order-f64-v1" and any(set(o['predecessors'])!=pred for o in part):raise ValueError('Incomplete order between neighboring waves')
        wave.append([loc[o['operation_id']] for o in part])
    resources=sorted({r for o in ops for g in o['necessary_resources'] for r in g['available_resources']});rmap={v:i for i,v in enumerate(resources)};a=np.array([[[rmap[r] for r in g['available_resources']] for g in o['necessary_resources']] for o in ops],dtype=np.int32)
    if a.shape!=(n,2,2) or any(len(set(a[i].ravel()))!=4 for i in range(n)):raise ValueError('Expected distinct eligible alternatives in two simultaneous resource groups')
    proc=np.array([[[o['processing_time_by_resource'][resources[k]] for k in rr] for rr in a[i]] for i,o in enumerate(ops)]);horizon=max(1.,float(proc.max(axis=(1,2)).sum()));seen=np.zeros((n,len(resources)),bool);seen[np.arange(n)[:,None,None],a]=True
    end=0
    def block(shape):
        nonlocal end
        count=int(np.prod(shape));z=np.arange(end,count+end,dtype=np.int32).reshape(shape);end+=count;return z
    t=block((n,));d=block((n,));cmax=block((1,))[0];Y=block(a.shape);U=block(seen.shape);pairs=[]
    for k in range(len(resources)):
        avail=np.flatnonzero(seen[:,k]).astype(np.int32);i,j=np.triu_indices(len(avail),k=1);ii,jj=avail[i],avail[j];pairs.append((ii,jj,block(ii.shape)))
    edges=np.array([(loc[p],loc[o["operation_id"]]) for o in ops for p in o["predecessors"]],dtype=np.int32).reshape(-1,2)
    return dict(free_order=data.get("shop_order_layout")=="two-station-job-order-f64-v1",edges=edges,ops=ops,ids=ids,resources=resources,a=a,proc=proc,horizon=horizon,seen=seen,wave=np.asarray(wave),t=t,d=d,cmax=cmax,Y=Y,U=U,pairs=pairs,nv=end)

def wave_primal(lay):
    if lay["free_order"]:return shop_order_point(lay)
    import itertools,numpy as np
    b=lay;chosen=np.zeros(b['nv']);clk=0.;evaluated=0
    for i,j in b['wave']:
        best=None
        for ai in itertools.product((0,1),repeat=2):
            ri=tuple(b['a'][i,h,a] for h,a in enumerate(ai));di=max(b['proc'][i,h,a] for h,a in enumerate(ai))
            for aj in itertools.product((0,1),repeat=2):
                rj=tuple(b['a'][j,h,a] for h,a in enumerate(aj));dj=max(b['proc'][j,h,a] for h,a in enumerate(aj));overlap=not set(ri).isdisjoint(rj);shift=di if overlap else 0.;v=di+dj if overlap else max(di,dj);evaluated+=1
                if best is None or v<best[0]:best=v,((i,ai,ri,di,0.),(j,aj,rj,dj,shift))
        span,jobs=best
        for k,ak,rk,dk,s in jobs:
            chosen[b['t'][k]]=clk+s;chosen[b['d'][k]]=dk
            for h,a in enumerate(ak):chosen[b['Y'][k,h,a]]=1;chosen[b['U'][k,rk[h]]]=1
        clk+=span
    chosen[b['cmax']]=clk
    for i,j,idx in b['pairs']:chosen[idx]=(chosen[b['t'][i]]+chosen[b['d'][i]]<=chosen[b['t'][j]]+1.e-8)
    return chosen,dict(method='All eligible two-operation machine and technician assignments per wave; disjoint pairs overlap and resource-sharing pairs serialize. Complete precedence barriers make the sum of minimum wave spans a global lower bound.',assignments_evaluated=evaluated,minimum_makespan=float(clk))

def wave_matrix(b):
    import numpy as np
    from scipy import sparse
    rows=[];cols=[];vals=[];sense=[];rhs=[];start=0
    def add(shape,sign,r,*terms):
        nonlocal start
        n=int(np.prod(shape));row=np.arange(start,start+n,dtype=np.int32).reshape(shape);start+=n
        for j,v in terms:rows.append(row.ravel());cols.append(np.broadcast_to(j,shape).astype(np.int32,copy=False).ravel());vals.append(np.broadcast_to(v,shape).astype(float,copy=False).ravel())
        rhs.append(np.broadcast_to(r,shape).astype(float,copy=False).ravel());sense.append(np.full(n,sign))
    t,d,m,Y,U,a,proc=b['t'],b['d'],b['cmax'],b['Y'],b['U'],b['a'],b['proc'];n=len(t);ix=np.arange(n)[:,None,None];wave=b['wave'];H=b['horizon'];shape=Y.shape[:2]
    add(shape,b'=',1,(Y[:,:,0],1),(Y[:,:,1],1));add(Y.shape,b'<',1,(Y,1));add(Y.shape,b'=',0,(U[ix,a],1),(Y,-1));absent=U[~b['seen']];add(absent.shape,b'=',0,(absent,1));add(shape,b'>',0,(d[:,None],1),(Y[:,:,0],-proc[:,:,0]),(Y[:,:,1],-proc[:,:,1]));
    before,after=b["edges"].T;add(before.shape,b'>',0,(t[after],1),(t[before],-1),(d[before],-1));add((n,),b'>',0,(m,1),(t,-1),(d,-1))
    for k,(i,j,x) in enumerate(b['pairs']):
        add(i.shape,b'>',-3*H,(t[j],1),(t[i],-1),(d[i],-1),(x,-H),(U[i,k],-H),(U[j,k],-H));add(i.shape,b'>',-2*H,(t[i],1),(t[j],-1),(d[j],-1),(x,H),(U[i,k],-H),(U[j,k],-H))
    matrix=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(start,b['nv'])).tocsc();return matrix,np.concatenate(rhs),np.concatenate(sense)

def wave_check(data,sol):
    import numpy as np
    b=wave_layout(data);n=len(b['t']);t,d,Y,U=b['t'],b['d'],b['Y'],b['U'];chosen=np.empty(b['nv']);v=sol.get('decision_values',sol.get('variables'));nt=b['ids'];res=b['resources']
    if "job_order_primal" in sol:
        if not b["free_order"]:raise ValueError("Unexpected shop order encoding")
        chosen=shop_order_unpack(sol["job_order_primal"],b["nv"])
    elif 'shop_wave_decisions' in sol:
        ck=sol['shop_wave_decisions'];chosen[t]=ck['starts'];chosen[d]=ck['durations'];chosen[b['cmax']]=ck['makespan'];chosen[Y]=ck['assignments'];chosen[U]=ck['resource_use'];
        for k,(i,j,x) in enumerate(b['pairs']):chosen[x]=ck['order_by_resource'][res[k]]
    elif isinstance(v,dict):
        if len(v)!=b['nv']:raise ValueError('Missing explicit decisions')
        chosen[b['cmax']]=v['C_max'];chosen[t]=[v['t_'+i] for i in nt];chosen[d]=[v['p_'+i] for i in nt]
        for i,op in enumerate(b['ops']):
            for h,g in enumerate(op['necessary_resources']):
                for a,r in enumerate(g['available_resources']):chosen[Y[i,h,a]]=v['Y_'+nt[i]+'_'+g['necessary_resource_id']+'_'+r]
            for k,r in enumerate(res):chosen[U[i,k]]=v['U_'+nt[i]+'_'+r]
        for k,(ii,jj,x) in enumerate(b['pairs']):chosen[x]=[v['X_'+nt[i]+'_'+nt[j]+'_'+res[k]] for i,j in zip(ii,jj)]
    else:raise ValueError('Missing job shop point')
    if not np.isfinite(chosen).all():raise ValueError('Nonfinite job shop decision')
    a=b['a'];ix=np.arange(n)[:,None,None];qty=chosen[Y];use=chosen[U];dur=chosen[d];starts=chosen[t];rep={};rows=0
    def add(k,z):
        nonlocal rows
        z=np.asarray(z);rep[k]=max(rep.get(k,0.),float(z.max(initial=0)));rows+=z.size
    add('assign',abs(qty.sum(axis=2)-1));add('different',qty-1);add('use_link',abs(use[ix,a]-qty));add('unused',abs(use[~b['seen']]));add('durations',(b['proc']*qty).sum(axis=2)-dur[:,None]);before,after=b["edges"].T;add('precedence',(starts+dur)[before]-starts[after]);add('makespan',starts+dur-chosen[b['cmax']]);H=b['horizon']
    for k,(i,j,idx) in enumerate(b['pairs']):
        x=chosen[idx];add('order_forward',starts[i]+dur[i]-starts[j]-H*(3-x-use[i,k]-use[j,k]));add('order_backward',starts[j]+dur[j]-starts[i]-H*(2+x-use[i,k]-use[j,k]))
    binary=chosen[Y[0,0,0]:];rep['bounds']=float(max(0.,-chosen.min(),binary.max()-1,abs(np.rint(binary)-binary).max()));rep['objective']=float(abs(sol.get('objective_value',sol.get('objective'))-chosen[b['cmax']]))
    if 'operations' in sol:
        ss={op['operation_id']:op for op in sol['operations']};bad=len(ss)!=n
        for i,oid in enumerate(nt):
            o=ss.get(oid,{});labels={g['necessary_resource_id']:g['resource_id'] for g in o.get('assigned_resources',[])};zero=starts[i];duration=dur[i];bad |= any(abs(o.get(k,-1e100)-val)>1.e-5 for k,val in [('start_time',zero),('duration',duration),('end_time',zero+duration)]) or any(labels.get(g['necessary_resource_id'])!=res[a[i,h,int(qty[i,h].argmax())]] for h,g in enumerate(b['ops'][i]['necessary_resources']))
        rep['operation_view']=float(bad)
    return dict(passed=bool(max(rep.values())<=1.e-5),variables=b['nv'],constraints=rows,residuals=rep,objective_recomputed=float(chosen[b['cmax']]),method='Original eligibility, precedence, duration, disjunction, makespan, binary values and all resource pair orders')

def solve_job_waves(data,limit=3600):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=wave_layout(data);initial,proof=wave_primal(b);mat,rhs,sense=wave_matrix(b);nv=b['nv'];c=np.zeros(nv);c[b['cmax']]=1;vt=np.full(nv,b'B');vt[:b['cmax']+1]=b'C';ub=np.ones(nv);ub[:b['cmax']+1]=gp.GRB.INFINITY;lb=np.zeros(nv);lb[b['cmax']]=proof['minimum_makespan'];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,vt,ub,lb;m.setAttr('Start',initial)
            if not b["free_order"]:m.Params.BestObjStop=proof['minimum_makespan']+1.e-7
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else initial
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        if b["free_order"]:
            score=float(v[b["cmax"]]);lower=proof["minimum_makespan"]
            md.update(source_variables=b["nv"],source_constraints=md["actual_counts"]["constraints"],reduced_model=md["actual_counts"])
            return dict(status="optimal" if abs(score-lower)<=1.e-6 else "feasible_not_proven_optimal",
                        objective=score,objective_value=score,best_bound=lower,optimality_certificate=proof,
                        solver_metadata=md,job_order_primal=shop_order_pack(v))
        ss=v[b['t']];dd=v[b['d']];y=v[b['Y']];res=b['resources'];ops=[]
        for i,o in enumerate(b['ops']):
            opts=[dict(necessary_resource_id=g['necessary_resource_id'],resource_id=res[b['a'][i,h,int(y[i,h].argmax())]]) for h,g in enumerate(o['necessary_resources'])];ops.append(dict(operation_id=o['operation_id'],job_id=o['job_id'],start_time=float(ss[i]),duration=float(dd[i]),end_time=float(ss[i]+dd[i]),assigned_resources=opts))
        value=float(v[b['cmax']]);lower=proof['minimum_makespan'];return dict(status='optimal' if abs(value-lower)<=1.e-6 else 'feasible_not_proven_optimal',objective_value=value,best_bound=lower,mip_gap=abs(value-lower)/max(1.,abs(value)),optimality_certificate=proof,solver_metadata=md,operations=ops,shop_wave_decisions=dict(starts=ss.tolist(),durations=dd.tolist(),makespan=value,assignments=y.tolist(),resource_use=v[b['U']].tolist(),order_by_resource={res[k]:v[idx].tolist() for k,(_,_,idx) in enumerate(b['pairs'])}))
    sol=export(v);sol['validation']=wave_check(data,sol)
    if not sol['validation']['passed']:sol=export(initial);sol['validation']=wave_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
