
import random
import statistics
from solver_support import cli, number, unique
from policy_checker import check_policy

def evaluate_policy(data):
    T=unique(data["types"],"types");d=len(T)
    lam={i:number(data["arrival_rate"][i],"arrival_rate",0,strict=True) for i in T}
    mu={i:number(data["patience_rate"][i],"patience_rate",0,strict=True) for i in T}
    r={(i,j):number(data["reward"][i][j],"reward") for i in T for j in T}
    if any(abs(r[i,j]-r[j,i])>1e-10 for i in T for j in T):raise ValueError("Rewards must be symmetric")
    pairs=[(i,j) for k,i in enumerate(T) for j in T[k:]]
    horizon=number(data["evaluation_horizon"],"evaluation_horizon",0,strict=True)
    reps=number(data.get("replications",1),"replications",1,integer=True)
    seed=number(data.get("seed",0),"seed",0,integer=True)
    policy=data["policy"];name=policy["name"]
    if name not in ("greedy_reward","wait","state_table"):raise ValueError("Unsupported evaluation policy")
    def decide(state):
        residual=state.copy();chosen=[]
        if name=="state_table":
            key=",".join(str(state[i]) for i in T)
            supplied=policy["actions"].get(key,[])
            for row in supplied:
                i,j=str(row["i"]),str(row["j"]);n=number(row["count"],"action count",0,integer=True)
                if i not in T or j not in T:raise ValueError("Unknown action type")
                residual[i]-=n;residual[j]-=n;chosen.append((i,j,n))
        elif name=="greedy_reward":
            for i,j in sorted(pairs,key=lambda p:r[p],reverse=True):
                if r[i,j]<=0:continue
                n=residual[i]//2 if i==j else min(residual[i],residual[j])
                residual[i]-=n;residual[j]-=n
                if n:chosen.append((i,j,n))
        if min(residual.values())<0:raise ValueError("Policy action violates participant capacity")
        return residual,chosen
    rewards=[];summaries=[];traces=[]
    for rep in range(reps):
        rng=random.Random(seed+104729*rep);state={i:0 for i in T};arrived={i:0 for i in T};left={i:0 for i in T};used={i:0 for i in T}
        reward=0;t=0;events=0;trace=[]
        while True:
            rates=[("arrival",i,lam[i]) for i in T]+[("departure",i,mu[i]*state[i]) for i in T]
            total=sum(rate for kind,i,rate in rates);t+=rng.expovariate(total)
            if t>horizon:break
            events+=1
            if events>number(data.get("max_events",1000000),"max_events",1,integer=True):raise ValueError("Event guard exceeded; no truncated estimate reported")
            u=rng.random()*total
            for kind,i,rate in rates:
                u-=rate
                if u<=0 and rate>0:break
            if kind=="arrival":state[i]+=1;arrived[i]+=1
            else:state[i]-=1;left[i]+=1
            # The policy sees only the post-event type counts; no patience clocks.
            state,actions=decide(state)
            earned=0
            for a,b,n in actions:
                used[a]+=n;used[b]+=n;earned+=r[a,b]*n
            reward+=earned
            if data.get("return_trace",False):trace.append({"time":t,"event":kind,"type":i,"matches":actions,"reward":earned,"state":state.copy()})
        ok=all(state[i]==arrived[i]-left[i]-used[i] for i in T)
        summaries.append({"final":state,"arrivals":arrived,"departures":left,"matched_participants":used,"passed":ok})
        rewards.append(reward)
        if data.get("return_trace",False):traces.append(trace)
    # A valid outer upper bound from long-run arrival flow conservation.
    # It is explicitly not the online DSM-R optimum.
    from scipy.optimize import linprog
    matrix=[[2 if a==b==i else int(a==i or b==i) for a,b in pairs] for i in T]
    bound=linprog([-r[a,b] for a,b in pairs],A_ub=matrix,b_ub=[lam[i] for i in T],bounds=(0,None),method="highs")
    return {"status":"PolicyEvaluatedNotOptimized","objective_value":None,"policy":policy,
      "evaluation_horizon":horizon,"sample_total_rewards":rewards,"sample_reward_rates":[v/horizon for v in rewards],
      "diagnostic_sample_mean_rate":statistics.mean(rewards)/horizon,
      "arrival_flow_upper_bound":float(-bound.fun) if bound.success else None,
      "limitation":"Unbounded-state continuous-time DSM-R is retained. Finite-horizon simulation is not a certified long-run value or an optimal policy. The arrival-flow LP is only an upper bound.",
      "verification":{"passed":all(s["passed"] for s in summaries),"state_balance":summaries,"no_queue_truncation":True,"same_type_match_uses_two":True},
      "traces":traces}

def solve(data):
    if data.get("mode","optimize")=="evaluate_policy":
        return evaluate_policy(data)
    if data.get("mode","optimize")!="optimize":
        raise ValueError("mode must be optimize or evaluate_policy")
    from average_reward import solve_average_reward
    payload = dict(data)
    payload["time_limit_seconds"] = 3600
    result = solve_average_reward(payload)
    result["validation"] = check_policy(payload, result)
    if not result["validation"]["passed"]:
        raise ValueError("Returned policy violates the retained DSM-R constraints: " + str(result["validation"]["errors"]))
    return result

if __name__=="__main__":cli(solve)
