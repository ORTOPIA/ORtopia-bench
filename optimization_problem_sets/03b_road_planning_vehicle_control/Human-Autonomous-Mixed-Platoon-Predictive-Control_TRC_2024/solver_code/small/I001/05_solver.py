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


def solve(case):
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
    args=parser.parse_args()
    raw=args.instance.read_bytes()
    result=solve(json.loads(raw))
    result["input_sha256"]=hashlib.sha256(raw).hexdigest()
    args.output.parent.mkdir(exist_ok=True,parents=True)
    args.output.write_text(json.dumps(result,default=str,allow_nan=False,indent=2),encoding="utf8")
