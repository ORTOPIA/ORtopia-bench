"""One finite GP-MPC horizon using N controls and N future tracking states."""
import argparse
import hashlib
import json
import math
from pathlib import Path
from statistics import NormalDist

from gp_numeric import F, digest, factor, linear_exact, need, nominal, prepare_gp, rat, root_upper, vec


def free_speeds(case):
    n,m=case["N"],case["N_a"]
    initial=vec(case["initial"]["current"]["av_velocities"])
    targets=vec(case.get("active_v_ref",case["v_ref"][:n]))
    need(targets==vec(case["v_ref"])[:n],"active references do not match the N future samples")
    timestep=rat(case["T"])
    effort,track,adjacent=(rat(case["weights"][key]) for key in ("R","Q_1","Q_2"))
    need(min(effort,track,adjacent,timestep)>0 and len(targets)==n,"positive objective weights and reference samples")
    dimension=n*m
    gram=[[F(0)]*dimension for _ in range(dimension)]
    rhs=[F(0)]*dimension
    def add(weight,terms,target=0):
        for i,a in terms:
            rhs[i]+=weight*a*target
            for j,b in terms:
                gram[i][j]+=weight*a*b
    for t in range(n):
        start=t*m
        add(track,[(start,1)],targets[t])
        for j in range(m):
            i=start+j
            if t:
                add(effort/timestep**2,[(i,1),(i-m,-1)])
            else:
                add(effort/timestep**2,[(i,1)],initial[j])
            if j:
                add(adjacent,[(i,1),(i-1,-1)])
    ld=factor(gram)
    x=linear_exact(ld,rhs)
    need(all(sum(a*b for a,b in zip(row,x))==target for row,target in zip(gram,rhs)),"exact stationarity")
    states=[initial]+[x[i:i+m] for i in range(0,dimension,m)]
    acceleration=[[(y-a)/timestep for a,y in zip(before,after)] for before,after in zip(states,states[1:])]
    value=(effort*sum(a*a for row in acceleration for a in row)
           +track*sum((row[0]-target)**2 for row,target in zip(states[1:],targets))
           +adjacent*sum((a-b)**2 for row in states[1:] for a,b in zip(row,row[1:])))
    return states,acceleration,value,ld[1]


def control_array(raw, count, dtype):
    import base64,zlib,numpy as np
    stream=zlib.decompressobj()
    size=count*np.dtype(dtype).itemsize
    decoded=stream.decompress(base64.b64decode(raw,validate=True),size+1)
    if len(decoded)!=size or not stream.eof or stream.unused_data:raise ValueError("Incomplete physical trajectory")
    return np.frombuffer(decoded,dtype=dtype)


def platoon_quantities(case):
    import numpy as np
    from fractions import Fraction
    n,m=case["N"],case["N_a"]
    h=case["T"];t0=case["k"];initial=case["initial"]["current"]
    if n<1 or m<2 or case["hv_count"]!=1 or h!=.25 or initial["sample_index"]!=t0:raise ValueError("Invalid single platoon")
    if case["active_v_ref"]!=case["v_ref"][:n] or len(case["active_v_ref"])!=n or case["indices"]["velocity_cost_state_times"]!=list(range(t0+1,t0+n+1)):raise ValueError("Invalid tracking horizon")
    unit=2**24
    def dyadic(values,factor):
        exact=[Fraction(str(value))*factor for value in values]
        if any(v.denominator!=1 for v in exact):raise ValueError("Starting data not on the registered dyadic grid")
        return np.array(list(map(int,exact)),dtype=np.int64)
    x0=dyadic(initial["av_velocities"],unit);p0=dyadic(initial["av_positions"],unit*4)
    target=dyadic(case["active_v_ref"],unit)
    weights=[case["weights"][key] for key in ("R","Q_1","Q_2")]
    if len(x0)!=m or len(p0)!=m or any(type(w) is not int or w<=0 for w in weights):raise ValueError("Invalid fleet or objective")
    return n,m,unit,x0,p0,target,weights


def audit_platoon(case,delta,position,submitted_gp=None):
    import math
    import numpy as np
    from fractions import Fraction as Q
    from statistics import NormalDist
    from gp_numeric import digest,nominal,prepare_gp,rat,root_upper,vec
    n,m,unit,initial,start,target,weights=platoon_quantities(case)
    R,A,B=weights
    speed=np.vstack((initial,initial+np.cumsum(delta,axis=0,dtype=np.int64)))
    if not np.array_equal(position[0],start) or np.any(position[1:]-position[:-1]!=speed[:-1]):
        raise ValueError("Position transition failed")
    lim=case["bounds"]
    if delta.min()*4<lim["acc_min"]*unit or delta.max()*4>lim["acc_max"]*unit or speed.min()<lim["v_min"]*unit or speed.max()>lim["v_max"]*unit:raise ValueError("Speed or acceleration limit failed")
    spacing=case["safety"]["Delta"]
    if np.min(position[:,:-1]-position[:,1:])<spacing*4*unit:raise ValueError("Inter-vehicle gap failed")
    ix=speed[1:];next_diff=np.vstack((delta[1:],np.zeros(m,dtype=np.int64)))
    grad=R*16*(delta-next_diff);grad[:,0]+=A*(ix[:,0]-target)
    adjacent=ix[:,:-1]-ix[:,1:];grad[:,:-1]+=B*adjacent;grad[:,1:]-=B*adjacent
    def norm2(z):
        bound=int(np.max(np.abs(z)))
        if bound==0:return 0
        flat=z.reshape(-1)
        if bound>=2**31:return sum(int(x)**2 for x in flat)
        chunk=max(1,min(65536,(2**62)//(bound**2)))
        return sum(int(np.dot(part,part)) for pos in range(0,len(flat),chunk) for part in [flat[pos:pos+chunk]])
    objective=Q(R*16*norm2(delta)+A*norm2(ix[:,0]-target)+B*norm2(adjacent),unit**2)
    # For a perturbation with fixed initial speeds, ||v||^2 <= N^2 ||Dv||^2.
    error=Q(norm2(grad)*n*n,16*R*unit**2)
    arx=case["arx"];aa,bb=vec(arx["c"]),vec(arx["b"])
    if arx["artifact"]["c"]!=arx["c"] or arx["artifact"]["b"]!=arx["b"] or digest(arx["artifact"])!=arx["provenance"]["artifact_sha256"]:raise ValueError("ARX artifact differs")
    posterior,alpha,mean_bound,_=prepare_gp(case,aa,bb)
    prob=rat(case["safety"]["p_def"]);zu=root_upper(1/(1-prob)) if prob>Q(1,2) else Q(0)
    now=case["initial"]["current"];k=case["k"];h=Q(1,4)
    nompos=rat(now["hv_position"]);mu=float(nompos);var=0.;trace=[]
    hist=case["initial"]["velocity_history"]
    hv={r["sample_index"]-k:rat(r["hv_velocity"]) for r in hist}
    av={r["sample_index"]-k:rat(r["last_av_velocity"]) for r in hist}
    if set(hv)!=set(av) or set(hv)!=set(range(-4,0)):raise ValueError("Missing ARX history")
    for t in range(n+1):
        tail_pos=Q(int(position[t,-1]),4*unit)
        if tail_pos-nompos-t*h*mean_bound-spacing-zu*root_upper(t*h*h*alpha)<0:raise ValueError("Robust human-vehicle gap failed")
        if float(tail_pos)-spacing-mu-NormalDist().inv_cdf(float(prob))*math.sqrt(var)<0:raise ValueError("Posterior gap failed")
        trace.append([mu,var])
        if t==n:break
        av[t]=Q(int(speed[t,-1]),unit)
        hv[t]=nominal(aa,bb,[hv[t-i] for i in range(1,5)],[av[t-i] for i in range(1,5)])
        if t==0 and hv[t]!=rat(now["hv_velocity"]):raise ValueError("Human initial velocity failed")
        mean,variance,_=posterior([float(hv[t-1]),float(av[t-1])])
        nompos+=h*hv[t];mu+=float(h)*(float(hv[t])+mean);var+=float(h*h)*variance
    if submitted_gp is not None:
        actual=np.array(submitted_gp,dtype=float);expected=np.array(trace)
        if actual.shape!=expected.shape or not np.allclose(actual,expected,rtol=1e-12,atol=1e-10):raise ValueError("GP posterior differs")
    return objective,error,trace


def solve_platoon_sparse(case,limit=3600):
    import os,time
    from verify_solution import exact_platoon_descriptor
    started=time.monotonic()
    deadline=min(started+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    import base64,zlib,numpy as np
    from scipy.linalg import eigh_tridiagonal,solve_banded
    n,m,unit,initial,start,target,weights=platoon_quantities(case)
    R,A,B=weights;w=16*R
    td=np.full(n,2.*w);td[-1]=w
    eig,U=eigh_tridiagonal(td,np.full(n-1,-float(w)))
    rhs=np.zeros((n,m))
    rhs[:,0]=A*target/unit;rhs[0]+=w*initial/unit
    transformed=U.T@rhs
    spatial=np.full(m,2.*B);spatial[0]=B+A;spatial[-1]=B
    ab=np.zeros((3,m));ab[0,1:]=-B;ab[2,:-1]=-B
    for j,val in enumerate(eig):
        ab[1]=spatial+val
        transformed[j]=solve_banded((1,1),ab,transformed[j],check_finite=False)
    future=np.rint((U@transformed)*unit).astype(np.int64)
    speed=np.vstack((initial,future));delta=np.diff(speed,axis=0)
    position=np.vstack((start,start+np.cumsum(speed[:-1],axis=0,dtype=np.int64)))
    objective,gap,trace=audit_platoon(case,delta,position)
    if np.max(np.abs(delta))>2**31-1:raise ArithmeticError("Control trace outside int32")
    exact=exact_platoon_descriptor(case,delta,position)
    proved=time.monotonic()
    if proved>deadline:
        raise TimeoutError('Shared clock expired before exact stationarity and source feasibility were certified')
    pack=lambda v:base64.b64encode(zlib.compress(v.tobytes(order="C"),5)).decode("ascii")
    return dict(instance_id=case["instance_id"],status="OPTIMAL_IMPLICIT_EXACT",exact_solution=exact,
                numeric_objective_semantics='Exact evaluated cost and interval for the feasible dyadic companion. The exact optimum is the symbolic objective in exact_solution.',
                solver_metadata=dict(full_model_optimality_proven=True,termination_reason='global_optimality_proof',
                                     objective_representation='implicit rational linear system plus exact objective expression',
                                     optimization_started_monotonic=started,exact_proof_monotonic=proved,
                                     active_optimization_seconds=proved-started,configured_time_limit_seconds=limit,
                                     source_model_counts={'variables_lower_bound':n*m,'constraints_lower_bound':2*n*m},
                                     solution_method='Factorized platoon stationary point and rigorous rational spacing enclosures'),
                objective=str(objective),objective_lower_bound=str(objective-gap),absolute_gap_bound=str(gap),
                speed_increment_le32=pack(delta.astype("<i4")),positions_le64=pack(position.astype("<i8")),
                speed_scale=unit,position_scale=4*unit,human_mean_and_variance=trace,
                size=dict(variables_lower_bound=n*m,constraints_lower_bound=2*n*m))




def solve(case,limit=3600):
    if case.get('control_encoding')=='dyadic_platoon_v1':return solve_platoon_sparse(case,limit)
    n,m,t0,step=case["N"],case["N_a"],case["k"],rat(case["T"])
    current=case["initial"]["current"]
    need(n>=1 and m>=2 and case["hv_count"]==1 and current["sample_index"]==t0,"unsupported model inputs")
    if "active_v_ref" in case:
        need(case["indices"]["velocity_cost_state_times"]==list(range(t0+1,t0+n+1))
             and case["formulation"]["variant"]=="full_gp_eq17_N_controls_N_plus_one_states","horizon labels")
    arx=case["arx"]
    need(digest(arx["artifact"])==arx["provenance"]["artifact_sha256"] and arx["artifact"]["sampling_interval"]==case["T"],"ARX evidence")
    a,b=vec(arx["c"]),vec(arx["b"])
    need(len(a)==len(b)==4 and arx["artifact"]["c"]==arx["c"] and arx["artifact"]["b"]==arx["b"],"ARX coefficients")
    posterior,amplitude,mean_bound,details=prepare_gp(case,a,b)
    v,u,value,pivots=free_speeds(case)
    pos=vec(current["av_positions"])
    nominal_pos=rat(current["hv_position"])
    mu,var=float(nominal_pos),0.0
    safety=rat(case["safety"]["Delta"])
    probability=rat(case["safety"]["p_def"])
    need(0<probability<1,"chance probability")
    quantile=NormalDist().inv_cdf(float(probability))
    upper_quantile=root_upper(1/(1-probability)) if probability>F(1,2) else F(0)
    amin,amax,vmin,vmax=(rat(case["bounds"][key]) for key in ("acc_min","acc_max","v_min","v_max"))
    hist=case["initial"]["velocity_history"]
    hv={row["sample_index"]-t0:rat(row["hv_velocity"]) for row in hist}
    av={row["sample_index"]-t0:rat(row["last_av_velocity"]) for row in hist}
    need(set(hv)==set(av)==set(range(-4,0)),"four lags required")
    av.update({t:row[-1] for t,row in enumerate(v)})
    stages=[];queries=[]
    feasible=True
    for t in range(n+1):
        speed_ok=all(vmin<=x<=vmax for x in v[t])
        av_safe=all(left-right>=safety for left,right in zip(pos,pos[1:]))
        hv_gap=pos[-1]-nominal_pos-t*step*mean_bound-safety-upper_quantile*root_upper(t*step**2*amplitude)
        feasible=feasible and speed_ok and av_safe and hv_gap>=0
        row=dict(time=t0+t,av_position=pos,av_speed=v[t],human_position_mean=mu,human_position_variance=var,
                 numeric_chance_slack=float(pos[-1]-safety)-mu-quantile*math.sqrt(var),lower_bound_chance_slack=hv_gap)
        stages.append(row)
        if t==n:
            continue
        row["acceleration"]=u[t]
        feasible=feasible and all(amin<=x<=amax for x in u[t])
        pos=[x+step*y for x,y in zip(pos,v[t])]
        hv[t]=nominal(a,b,[hv[t-i] for i in range(1,5)],[av[t-i] for i in range(1,5)])
        if not t:
            need(hv[t]==rat(current["hv_velocity"]),"inconsistent initial human speed")
        pair=[hv[t-1],av[t-1]]
        g,s2,res=posterior([float(y) for y in pair])
        queries.append(dict(time=t0+t,input_time=t0+t-1,input_pair=pair,nominal_human_speed=hv[t],
                            posterior_mean=g,posterior_variance=s2,linear_solve_residual=res))
        nominal_pos+=step*hv[t]
        mu+=float(step)*(float(hv[t])+g)
        var+=float(step*step)*s2
    return dict(instance_id=case["instance_id"],status="OPTIMAL" if feasible else "LOWER_BOUND_ONLY",
                formulation="One full-GP prediction horizon. N controls, N+1 states including the initial observation. "
                            "Track the N future states and retain the printed variance and objective weights.",
                exact_lower_bound=value,objective_value=value if feasible else None,global_optimum_proved=feasible,
                exact_positive_convex_pivots=pivots,convex_stationarity_coordinates=n*m,
                horizon=n,fleet=m,training_rows=case["gp"]["n"],stages=stages,posterior=queries,gp_checks=details)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--instance",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--time-limit",type=float,default=3600)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:
        parser.error('--time-limit must be positive and at most 3600')
    raw=args.instance.read_bytes()
    result=solve(json.loads(raw),args.time_limit)
    result["input_sha256"]=hashlib.sha256(raw).hexdigest()
    args.output.parent.mkdir(exist_ok=True,parents=True)
    args.output.write_text(json.dumps(result,default=str,allow_nan=False,indent=2),encoding="utf8")
