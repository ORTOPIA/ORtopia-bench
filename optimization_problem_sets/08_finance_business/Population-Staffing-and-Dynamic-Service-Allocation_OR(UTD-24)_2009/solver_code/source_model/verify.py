"""Independent checks of admissibility, sample results, and the original stochastic clocks."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
from statistics import fmean, stdev
import numpy as np
from analytic import original_bounds


def require(ok, message):
    if not ok:
        raise ValueError(message)


def close(a,b,tag,atol=2e-7):
    require(math.isfinite(a) and math.isfinite(b) and math.isclose(a,b,rel_tol=4e-11,abs_tol=atol),tag)


def allocate(z,staff,rank,cls,pools,mu):
    """Policy is an induction on residual pool capacity and available customers in each class."""
    remaining=z.copy()
    free=staff.copy()
    allocation=[0.0]*len(cls)
    for j in rank:
        i,k=cls[j],pools[j]
        assigned=min(remaining[i],free[k])
        require(assigned>=0,"negative service")
        remaining[i]-=assigned
        free[k]-=assigned
        allocation[j]=assigned
    completions=[0.0]*len(z)
    for i,rate,v in zip(cls,mu,allocation):
        completions[i]+=rate*v
    require(min(remaining)>=0 and min(free)>=0,"pool or customer capacity")
    return remaining,completions


def replay(p,b,priority,rep_seed,expected_atom,trace=None):
    """Invert the integrated competing hazards independently at each observed event or intensity knot."""
    m=len(p["gamma"])
    cls=[i-1 for i in p["activity_class"]]; pools=[i-1 for i in p["activity_pool"]]
    atoms=p["arrival_law"]["atoms"]
    weights=[float(a["weight"]) for a in atoms]
    engine=np.random.RandomState(int(rep_seed))
    mark=float(engine.random_sample())*sum(weights)
    atom_index=next(i for i in range(len(weights)) if sum(weights[:i+1])>mark)
    require(atom_index==expected_atom,"arrival intensity-law draw")
    atom=atoms[atom_index]
    knots=sorted({t for component in atoms for t in component["knots"]})
    rates=np.column_stack([np.interp(knots,atom["knots"],col) for col in zip(*atom["rates"])]).tolist()
    t=0.; z=[0]*m; abandoned=[0]*m; exits=[0]*m; entered=[0]*m
    queue_cost=0.; count=0
    for seg,end in enumerate(knots[1:]):
        start=knots[seg]; end=float(end)
        slope=[(float(v)-float(u))/(end-start) for u,v in zip(rates[seg],rates[seg+1])]
        total_slope=sum(slope)
        while t < end:
            q,services=allocate(z,b,priority,cls,pools,p["mu"])
            arrivals=[float(y)+s*(t-start) for y,s in zip(rates[seg],slope)]
            abandon=[g*qi for g,qi in zip(p["gamma"],q)]
            rate=sum(arrivals)+sum(services)+sum(abandon)
            span=end-t
            mass=span*(rate+total_slope*span/2)
            cost_rate=sum(v*a for v,a in zip(p["p"],abandon))
            threshold=-math.log1p(-float(engine.random_sample()))
            if threshold>=mass:
                queue_cost+=span*cost_rate
                t=end
                break
            duration=2*threshold/(rate+math.sqrt(max(0.,rate*rate+2*total_slope*threshold)))
            require(0<=duration<=span+1e-9,"event outside its affine intensity segment")
            t+=duration
            queue_cost+=duration*cost_rate
            hazards=[v+s*duration for v,s in zip(arrivals,slope)]+services+abandon
            mark=float(engine.random_sample())*sum(hazards)
            acc=0.; channel=None
            for j,h in enumerate(hazards):
                acc+=h
                if mark<acc:
                    channel=j
                    break
            require(channel is not None and hazards[channel]>0,"event with zero conditional hazard")
            kind,i=divmod(channel,m)
            if trace is not None:
                require(count<len(trace),"missing trace event")
                stored=trace[count]
                require(len(stored)==3 and stored[1:]==[kind,i],"trace event kind or customer class")
                close(t,stored[0],"trace event time")
            if kind==0:
                z[i]+=1; entered[i]+=1
            else:
                require(z[i]>=1,"departing empty class")
                z[i]-=1
                if kind==1:
                    exits[i]+=1
                else:
                    abandoned[i]+=1
            count+=1
    require(trace is None or count==len(trace),"extra trace events")
    require(all(zi==a-s-h for zi,a,s,h in zip(z,entered,exits,abandoned)),"population balance (4)")
    return (sum(v*h for v,h in zip(p["p"],abandoned)),queue_cost,
            {"events":count,"arrivals":sum(entered),"completions":sum(exits),"abandonments":sum(abandoned),
             "terminal_population":z})


def validate_instance(p):
    m,r,ell=p["m"],p["r"],p["ell"];require(p["T"]>0 and min(m,r,ell)>0,"positive dimension or horizon")
    for key,length in (("gamma",m),("p",m),("mu",ell),("c",r),("activity_class",ell),("activity_pool",ell)):
        require(len(p[key])==length,"input dimension "+key)
    require(all(0<x<=m for x in p["activity_class"]) and all(0<k<=r for k in p["activity_pool"]),"activity mapping")
    require(all(x>0 and math.isfinite(x) for x in p["mu"]+p["gamma"]),"completion and patience rates")
    require(all(x>=0 and math.isfinite(x) for x in p["c"]+p["p"]),"nonnegative costs")
    require(p["poisson_clock_law"]["rate"]==1,"unit Poisson clocks")
    atoms=p["arrival_law"]["atoms"];require(bool(atoms),"missing joint intensity law")
    for atom in atoms:
        t=atom["knots"]; values=atom["rates"]
        require(t[0]==0 and t[-1]==p["T"] and all(a<b for a,b in zip(t,t[1:])),"time knots")
        require(atom["weight"]>0 and len(t)==len(values),"atom weight or knot count")
        require(all(len(row)==m and all(v>=0 and math.isfinite(v) for v in row) for row in values),"nonnegative continuous class intensity")


def verify(instance,solution):
    p=instance["parameters"]; validate_instance(p)
    s=solution["policy"];b=list(map(float,s["staffing"]));rank=s["priority"]
    require(len(b)==p["r"] and all(x>=0 and math.isfinite(x) for x in b),"staffing domain")
    require(sorted(rank)==list(range(p["ell"])) and all(type(j) is int for j in rank),"priority must cover each original activity")
    ev=solution["evaluation"]; n=ev["paths"]; count=ev["abandonment_costs"]; comp=ev["compensator_costs"]
    seeds=ev["seeds"];atoms=ev["atom_indices"];trace=solution["trace"]
    require(n>=2 and all(len(col)==n for col in (count,comp,seeds,atoms)),"held-out evaluation lengths")
    require(len(set(seeds))==n and all(type(v) is int and 0<=v<2**32 for v in seeds),"duplicate or invalid evaluation seed")
    require(all(type(i) is int and 0<=i<len(p["arrival_law"]["atoms"]) for i in atoms),"invalid intensity-law realization")
    require(all(v>=0 and math.isfinite(v) for v in count+comp),"negative or non-finite estimate")
    require(solution["claim"]=="admissible_policy_expected_cost_estimate" and solution["global_optimality_proved"] is False
            and solution["objective_sense"]=="min" and solution["case_id"]==instance["case_id"]
            and solution["model_scope"]=="original_continuous_time_population_equations_1_to_7","unsupported claim or scope")
    search=solution["search"]
    train=search["training_seeds"]; select=search["selection_seeds"]
    require(len(set(train+select+seeds))==len(train)+len(select)+n,"search or selection used evaluation seeds")
    for group,observed in (("training",train),("selection",select),("heldout",seeds)):
        key=f"{instance['case_id']}|{instance['seed']}|{group}".encode()
        base=int.from_bytes(sha256(key).digest()[:4],"little")
        require(observed==[(base+j)%2**32 for j in range(len(observed))],"unregistered seed schedule")
    winner=min(search["selection_shortlist"],key=lambda c:c["estimated_cost"])
    require(winner["staffing"]==b and winner["priority"]==rank and search["training_candidates"]>=len(search["selection_shortlist"]),
            "evaluation policy differs from selected policy")
    payroll=sum(k*c for k,c in zip(b,p["c"]))
    close(payroll,ev["personnel_cost"],"whole-horizon staffing cost")
    estimate=payroll+fmean(count)
    close(estimate,ev["mean_cost"],"total policy cost estimate")
    close(estimate,solution["value"],"policy point estimate")
    close(payroll+fmean(comp),ev["mean_compensator_cost"],"integrated-hazard objective estimate")
    close(stdev(count)/math.sqrt(n),ev["standard_error"],"sample standard error")
    confidence=audit_confidence(p,ev,payroll,count)
    require(trace["seed"]==seeds[0] and trace["atom_index"]==atoms[0],"audit trace matches evaluation path")
    audited=[]
    for j in sorted({0,n//2,n-1}):
        a,h,detail=replay(p,b,rank,seeds[j],atoms[j],trace["events"] if j==0 else None)
        close(a,count[j],"abandonment-count valuation mismatch")
        close(h,comp[j],"integrated-intensity valuation mismatch")
        audited.append(dict(index=j,seed=seeds[j],**detail))
    return {"passed":True,"scope":"population model equations (1)-(7), continuous time, synthetic source-family input",
            "claim":"admissible_policy_with_estimated_population_cost","full_model_global_optimum_proved":False,
            "objective_estimate":estimate,"whole_segment_staffing_cost":payroll,
            "compensator_mean_cost":payroll+fmean(comp),"held_out_paths":n,
            "policy_cost_99pct_confidence_interval":confidence,
            "observed_intensity_atom_frequencies":dict(Counter(atoms)),"independent_rng_replays":audited,
            "deterministic_bounds":original_bounds(p,b),
            "policy_domain":"Source permits real nonnegative b and X. At each actual event this policy updates the allocation, "
                            "using only observed class populations and fixed staffing and priorities. Between events allocations stay constant. "
                            "Greedy allocation in residual pool and class capacity proves (2)-(3) at every time on every realization; "
                            "the replay recomputes all three Poisson-clock event channels and the balance (4)."}


def audit_confidence(p,ev,payroll,losses):
    n=len(losses);alpha=1-ev["confidence"];close(alpha,.01,"confidence level")
    masses=[];weights=[]
    for atom in p["arrival_law"]["atoms"]:
        ts=atom["knots"]
        masses.append(sum((b-a)*.5*(sum(lt)+sum(rt)) for a,b,lt,rt in zip(ts,ts[1:],atom["rates"],atom["rates"][1:])))
        weights.append(atom["weight"])
    M=max(masses);h=ev["truncation_arrivals"];pmax=max(p["p"])
    require(type(h) is int and h>M,"Chernoff truncation must be above the Poisson mean")
    close(M,ev["poisson_mean_cap"],"maximum conditional arrival mean")
    bound=h*pmax;close(bound,ev["truncation_cost"],"truncated abandonment cost")
    excess=(0. if M==0 else pmax*M*math.exp(max(-700.,-M+h*(1+math.log(M/h)))))
    close(excess,ev["truncation_expected_excess_upper"],"Poisson tail allowance")
    clipped=[min(v,bound) for v in losses];mean=fmean(clipped);factor=math.log(4/alpha)
    radius=stdev(clipped)*math.sqrt(2*factor/n)+7*bound*factor/(3*(n-1))
    cap=payroll+pmax*sum(u*v for u,v in zip(masses,weights))/sum(weights)
    close(cap,ev["deterministic_policy_upper"],"deterministic upper cost from total arrivals")
    interval=[payroll+max(0.,mean-radius),min(cap,payroll+mean+radius+excess)]
    reported=ev["policy_mean_confidence_interval"]
    require(len(reported)==2 and reported[0]<=reported[1],"invalid policy confidence interval")
    for a,b in zip(interval,reported):
        close(a,b,"expected-cost confidence interval")
    return interval


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance",type=Path); parser.add_argument("solution",type=Path);parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    report=verify(json.loads(args.instance.read_bytes()),json.loads(args.solution.read_bytes()))
    if args.out:
        args.out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(json.dumps(report,ensure_ascii=False))
