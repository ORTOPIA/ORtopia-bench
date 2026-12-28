"""One tandem clinic, one shared appointment roster, exact original waiting/overtime costs."""
def clinic_roster(data):
    import numpy as np
    p=data["shared_clinic"];n=p["patients"];s=p["scenarios"]
    if data["clinic_roster_layout"]!="tandem-appointments-f64-v1" or type(n) is not int or n<4 or s!=5:raise ValueError("Invalid clinic roster")
    rng=np.random.Generator(np.random.PCG64(p["seed"]))
    standard=rng.integers(8,29,n,dtype=np.int16).astype(float)*.25
    cw=rng.integers(3,14,n,dtype=np.int16).astype(float)*.25
    ci=rng.integers(3,9,2).astype(float)*.25;co=rng.integers(7,16,2).astype(float)*.25
    last1=rng.permutation(np.array([2.,3.5,4.,6.25,7.5]));last2=rng.permutation(np.array([1.5,2.75,3.25,5.25,6.]))
    base1=np.r_[0,np.cumsum(standard[:-1])]
    a2=base1+standard;a2[-1]=base1[-1]+last1.min()
    end1=base1[-1]+last1;end2=end1+last2
    H=np.array([end1.mean(),end2.mean()])
    return n,s,standard,cw,ci,co,last1,last2,base1,a2,H

def clinic_data(n,seed):
    import random
    return dict(clinic_roster_layout="tandem-appointments-f64-v1",shared_clinic=dict(patients=n,scenarios=5,seed=random.Random(seed).getrandbits(63),
        calibration="Heterogeneous advance service standards. At the transfer to the final patient, common end-of-session treatment conditions affect both stations. Wait and personal hold have equal unit rates per patient; station idle and release have equal unit rates per station."),
        time_limit_seconds=3600)

def clinic_pack(x):
    import numpy as np,base64,zlib
    return base64.b64encode(zlib.compress(np.asarray(x,dtype='<f8').tobytes())).decode('ascii')

def clinic_unpack(value,n):
    import numpy as np,base64,zlib
    size=n*16
    if type(value) is not str or len(value)>2*size:raise ValueError("Wrong appointment buffer")
    raw=base64.b64decode(value,validate=True);obj=zlib.decompressobj();out=obj.decompress(raw,size+1)
    if not obj.eof or obj.unused_data or obj.unconsumed_tail or len(out)!=size:raise ValueError("Invalid appointment buffer")
    a=np.frombuffer(out,dtype='<f8').reshape(n,2)
    if not np.isfinite(a).all():raise ValueError("Nonfinite appointment")
    return a

def roster_check(data,solution):
    import numpy as np
    import math
    n,S,ds,cw,ci,co,last1,last2,base1,a2,H=clinic_roster(data)
    named=solution.get("decision_values")
    if named is not None:
        if ("clinic_appointments" in solution or not isinstance(named,dict)
                or not all(type(v) in (int,float) and math.isfinite(v) for v in named.values())):
            raise ValueError("Ambiguous or nonfinite appointment map")
        planned=[[f'a_k{i+1}_n{j+1}' for j in range(2)] for i in range(n)]
        A=np.array([[named[key] for key in row] for row in planned],dtype=float)
        extra=set(named)-{key for row in planned for key in row}
    else:A=clinic_unpack(solution["clinic_appointments"],n)
    claims=[solution[key] for key in ("objective","objective_value") if key in solution]
    if not all(type(v) in (int,float) and math.isfinite(v) for v in claims):raise ValueError("Nonfinite clinic cost")
    res={}
    def le(key,x):res[key]=max(res.get(key,0.),float(np.max(np.asarray(x),initial=0)))
    le('appointment order',A[:-1]-A[1:]);le('station order',A[:,0]-A[:,1]);le('origin',abs(A[0,0]))
    le('lower bounds',-A);le('planning horizons',A-H)
    costs=[];bound=[]
    for sc in range(S):
        d1=ds.copy();d1[-1]=last1[sc];d2=np.r_[ds[1:-1],last1[sc],last2[sc]]
        pre2=np.r_[0,np.cumsum(d2[:-1])]
        s1=base1+np.maximum.accumulate(A[:,0]-base1)
        ready=np.maximum(A[:,1],s1+d1)
        s2=pre2+np.maximum.accumulate(ready-pre2)
        staff1=np.r_[A[0,0],s1[:-1]+d1[:-1]];staff2=np.r_[A[0,1],s2[:-1]+d2[:-1]]
        v1=np.maximum(A[:,0],staff1);v2=np.maximum(A[:,1],staff2)
        if named is not None and extra:
            # The compact policy contains exactly A. Verify each additional
            # submitted coordinate against the same FCFS replay, including
            # either legal choice of selector when the two arguments tie.
            for i in range(n):
                for j in range(2):
                    suffix=f'_o{sc+1}_k{i+1}_n{j+1}'
                    vals={'s':(s1,s2)[j][i],'r':(A[i,0] if j==0 else ready[i]),'v':(v1,v2)[j][i]}
                    for group,expected in vals.items():
                        key=group+suffix
                        if key in extra:
                            le('reported recourse',abs(named[key]-expected));extra.remove(key)
                    for group,enabled,previous in (('z',j>0,s1[i]+d1[i]),('y',i>0,(staff1,staff2)[j][i])):
                        key=group+suffix
                        if enabled and key in extra:
                            flag=named[key]
                            le('selector domain',min(abs(flag),abs(1-flag)))
                            le('selector branch',abs(vals['r' if group=='z' else 'v']-(A[i,j] if flag>.5 else previous)))
                            extra.remove(key)
        # The max selectors can be read from these two compared values.
        # Evaluate source (11)-(26) directly, including individual delay terms.
        le('physical starts',np.maximum(A[:,0],v1)-s1);le('physical starts',np.maximum(ready,v2)-s2)
        finish=np.maximum(H,[s1[-1]+d1[-1],s2[-1]+d2[-1]])
        patient=(s1-A[:,0])+(s2-ready)+(ready-s1-d1)
        station=np.array([(s1-v1).sum()+(v1[1:]-staff1[1:]).sum(),(s2-v2).sum()+(v2[1:]-staff2[1:]).sum()])
        costs.append(float(cw@patient+ci@station+co@(finish-H)))
        bound.append(float(co@np.maximum(0,np.array([d1.sum(),d1[0]+d2.sum()])-H)))
    if named is not None and extra:raise ValueError('Unrecognized clinic coordinates')
    obj=float(np.mean(costs));lb=float(np.mean(bound))
    for claim in claims:le('objective',abs(obj-claim))
    # First station arrival and first patient staff readiness are identities.
    rows=S*(2*n*2+n+4*n+2+4*(n-1)*2+4+1)+(n-1)*2+n+1
    return dict(passed=max(res.values())<=1e-5,variables=2*n+5*S*n*2+S*2+S,constraints=rows,direct_variables=2*n-1,
                objective_recomputed=obj,physical_overtime_lower_bound=lb,scenario_costs=costs,
                method='All original tandem order, max recourse, patient and station delays, shift end and five scenario costs',residuals=res)

def solve_roster(data):
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    import os,time
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    n,S,ds,cw,ci,co,ls,l2,b1,b2,H=clinic_roster(data)
    # Translation is for numeric stability: every mathematical appointment
    # remains selectable throughout its full original interval.
    blocks={};end=0
    for k,size in [('a1',n),('a2',n),('s1',n),('s2',n-1),('tail',S),('w',n-1),('wt',S),('idle1',S),('idle2',S),('ot1',S),('ot2',S)]:
        blocks[k]=np.arange(end,end+size,dtype=np.int32);end+=size
    a1,a2,s1,s2,tail,w,wt,i1,i2,o1,o2=blocks.values()
    rr=[];cc=[];vv=[];rh=[];sn=[];rows=0
    def row(size,sense,rhs,*terms):
        nonlocal rows
        er=np.arange(rows,rows+size,dtype=np.int32);rows+=size
        for col,mul in terms:
            rr.append(er);cc.append(np.broadcast_to(col,(size,)));vv.append(np.broadcast_to(float(mul),(size,)))
        rh.append(np.broadcast_to(rhs,(size,)));sn.append(np.full(size,sense,dtype='S1'))
    for a,b in ((a1,b1),(a2,b2)):row(n-1,b'<',np.diff(b),(a[:-1],1),(a[1:],-1))
    row(n,b'<',b2-b1,(a1,1),(a2,-1))
    row(n,b'<',0,(a1,1),(s1,-1));row(n-1,b'<',0,(s1[:-1],1),(s1[1:],-1))
    row(n-1,b'<',0,(a2[:-1],1),(s2,-1));row(n-1,b'<',0,(s1[:-1],1),(s2,-1))
    row(n-2,b'<',0,(s2[:-1],1),(s2[1:],-1))
    row(S,b'<',ls-ls.min(),(a2[-1],1),(tail,-1));row(S,b'<',0,(s1[-1],1),(tail,-1));row(S,b'<',0,(s2[-1],1),(tail,-1))
    row(n-1,b'=',0,(w,1),(s2,-1),(a1[:-1],1));row(S,b'=',0,(wt,1),(tail,-1),(a1[-1],1))
    row(S,b'=',0,(i1,1),(s1[-1],-1),(a1[0],1));row(S,b'=',0,(i2,1),(tail,-1),(a2[0],1))
    t1=b1[-1]+ls-H[0];t2=b1[-1]+ls+l2-H[1];ot1=t1.clip(0);ot2=t2.clip(0)
    row(S,b'<',ot1-t1,(s1[-1],1),(o1,-1));row(S,b'<',ot2-t2,(tail,1),(o2,-1))
    lower=np.full(end,-gp.GRB.INFINITY);upper=np.full(end,gp.GRB.INFINITY)
    lower[a1]=-b1;lower[a2]=-b2;upper[a1]=H[0]-b1;upper[a2]=H[1]-b2;upper[a1[0]]=0
    lower[s1]=-b1;lower[s2]=-b2[:-1];lower[tail]=-(b1[-1]+ls);lower[w[0]:]=0
    cost=np.zeros(end);cost[w]=cw[:-1];cost[wt]=cw[-1]/S;cost[i1]=ci[0]/S;cost[i2]=ci[1]/S;cost[o1]=co[0]/S;cost[o2]=co[1]/S
    # The feasible synchronized roster attains zero translated cost. Positive-rate
    # nonnegative delay and excess overtime variables must therefore vanish at every optimum.
    if not np.all(lower[cost>0]==0) or not np.all(cost>=0):raise AssertionError("Invalid clinic cost bounds")
    upper[cost>0]=0
    m=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rows,end)).tocsc()
    del rr,cc,vv
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=end,numconstrs=rows,obj=cost,lb=lower,ub=upper,rhs=np.concatenate(rh),sense=np.concatenate(sn),constr_csc=(m.data,m.indices,m.indptr)) as model:
            del m,rh,sn
            model.Params.TimeLimit=max(.001,deadline-time.monotonic()-2);model.Params.Method=1;model.Params.Presolve=2
            # The translated zero point is dual feasible at zero multipliers
            # and primal feasible, with every positive cost at its lower bound.
            # Start the native LP at this public primal/dual certificate.
            # Presolve the original ordered-appointment system with its certified cost bounds.
            model.optimize()
            if not model.SolCount or abs(model.ObjVal)>1e-5:raise RuntimeError("Native reduced LP did not attain the physical bound")
            result=np.array(model.getAttr('X'));A=np.column_stack((b1+result[a1],b2+result[a2]));value=float((co[0]*ot1+co[1]*ot2).mean()+model.ObjVal)
            metadata=dict(raw_status=model.Status,returned_native_incumbent=True,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                          runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,source_direct_appointments=2*n-1,certified_zero_cost_coordinates=int((cost>0).sum()))
    sol=dict(status='optimal',objective=value,objective_value=value,best_bound=float((co[0]*ot1+co[1]*ot2).mean()),mip_gap=0,clinic_appointments=clinic_pack(A),
             solver_metadata=metadata,formulation='Exact minimum-start LP for the source equal matched patient and staff waiting rates. Early starts share one duration prefix. Every final scenario and the entire appointment vector are retained.')
    sol['validation']=roster_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def clinic_cli():
    import argparse,json
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('--scale',choices=['large'],required=True);p.add_argument('--size',type=int,default=500001);p.add_argument('--seed',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();d=clinic_data(args.size,args.seed);args.out.mkdir(parents=True,exist_ok=True)
    for name,obj in (('instance',d),('solution',solve_roster(d))):(args.out/(name+'.json')).write_text(json.dumps(obj,separators=(',',':'),allow_nan=False)+'\n','utf8')
