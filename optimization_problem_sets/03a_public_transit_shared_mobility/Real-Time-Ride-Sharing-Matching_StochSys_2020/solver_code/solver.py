
import random
import statistics
from solver_support import cli, number, unique
from policy_checker import recommend, check_policy

def evaluate_policy(data):
    I=unique(data["driver_types"],"driver_types");J=unique(data["passenger_types"],"passenger_types")
    horizon=number(data["horizon"],"horizon",0,strict=True)
    periods=data["periods"]
    if not periods:raise ValueError("At least one piecewise-constant rate period required")
    previous=0;cfg=[]
    weight={(i,j):number(data["weight"][i][j],"weight",0) for i in I for j in J}
    for raw in periods:
        if number(raw["start"],"start",0)!=previous:raise ValueError("Periods must partition [0,horizon]")
        end=number(raw["end"],"end",previous,strict=True);previous=end
        lam={i:number(raw["driver_arrival"][i],"driver_arrival",0) for i in I}
        theta={i:number(raw["abandonment"][i],"abandonment",0) for i in I}
        mu={j:number(raw["passenger_arrival"][j],"passenger_arrival",0) for j in J}
        pickup={(i,j):number(raw["pickup_time"][i][j],"pickup_time",0) for i in I for j in J}
        patience={}
        for j in J:
            vals=[(number(a,"patience",0),number(p,"probability",0)) for a,p in raw["patience_distribution"][j]]
            if abs(sum(p for a,p in vals)-1)>1e-9:raise ValueError("Patience probabilities must sum to one")
            patience[j]=vals
        cfg.append((float(raw["start"]),end,lam,theta,mu,pickup,patience))
    if previous!=horizon:raise ValueError("Final period must end at horizon")
    initial={i:number(data["initial_drivers"][i],"initial_drivers",0,integer=True) for i in I}
    reps=number(data.get("replications",1),"replications",1,integer=True)
    seed=number(data.get("seed",0),"seed",0,integer=True)
    policy=data["policy"];name=policy["name"]
    if name not in ("max_expected_immediate_reward","priority","reject_all","accept_positive_available"):raise ValueError("Unsupported policy evaluator")
    if name=="priority" and any(set(policy["priority"][j])!=set(I) or len(policy["priority"][j])!=len(I) for j in J):raise ValueError("Priority must permute driver types")
    traces=[];rewards=[];balances=[]
    for rep in range(reps):
        events_rng=random.Random(seed+104729*rep);patience_rng=random.Random(seed+104729*rep+99991)
        Q=initial.copy();arrived={i:0 for i in I};abandoned={i:0 for i in I};matched={i:0 for i in I}
        reward=0;trace=[];clock=0;events=0
        for start,end,lam,theta,mu,pickup,patience in cfg:
            clock=start
            while clock<end:
                rates=[("driver",i,lam[i]) for i in I]+[("abandon",i,theta[i]*Q[i]) for i in I]+[("passenger",j,mu[j]) for j in J]
                total=sum(r for kind,k,r in rates)
                if total==0:break
                dt=events_rng.expovariate(total)
                if clock+dt>=end:break
                clock+=dt;events+=1
                if events>number(data.get("max_events",1000000),"max_events",1,integer=True):raise ValueError("Event guard exceeded; no truncated result reported")
                draw=events_rng.random()*total
                for kind,k,rate in rates:
                    draw-=rate
                    if draw<=0 and rate>0:break
                record={"time":clock,"event":kind,"type":k}
                if kind=="driver":Q[k]+=1;arrived[k]+=1
                elif kind=="abandon":Q[k]-=1;abandoned[k]+=1
                else:
                    j=k;available=[i for i in I if Q[i]>0]
                    # Decide with current state and known distributions only.
                    chosen=recommend(policy,I,j,Q,weight,pickup,patience)
                    # The current passenger's hidden patience is sampled AFTER the decision.
                    draw=patience_rng.random();realized=patience[j][-1][0]
                    for a,p in patience[j]:
                        draw-=p
                        if draw<=0:realized=a;break
                    accepted=chosen is not None and realized>=pickup[chosen,j]
                    record.update(recommended=chosen,accepted=accepted,revealed_patience=realized)
                    if accepted:Q[chosen]-=1;matched[chosen]+=1;reward+=weight[chosen,j]
                if data.get("return_trace",False):trace.append(record)
                if min(Q.values())<0:raise AssertionError("Negative driver inventory")
        ok=all(Q[i]==initial[i]+arrived[i]-abandoned[i]-matched[i] for i in I)
        balances.append({"final":Q,"arrivals":arrived,"abandonments":abandoned,"matches":matched,"passed":ok})
        rewards.append(reward)
        if data.get("return_trace",False):traces.append(trace)
    return {"status":"PolicyEvaluatedNotOptimized","objective_value":None,
      "policy":policy,"path_rewards":rewards,"diagnostic_sample_mean":statistics.mean(rewards),
      "limitation":"The selected criterion is pathwise over nonanticipative policies. This evaluator provides feasible-policy sample paths, not an all-path optimal policy or an expected-value replacement.",
      "verification":{"passed":all(b["passed"] for b in balances),"state_balance":balances,"patience_revealed_after_decision":True},
      "traces":traces}

def solve(data):
    if data.get("shared_driver_market")=="dedicated-single-pool-affine-types-v1":
        from shared_driver_policy import policy_solve
        return policy_solve(data)
    mode=data.get("mode","optimize")
    if mode=="evaluate_policy":
        result = evaluate_policy(data)
        result["validation"] = check_policy(data,result)
        if not result["validation"]["passed"]:
            raise ValueError("Invalid policy: " + str(result["validation"]["errors"]))
        return result
    if mode!="optimize":
        raise ValueError("mode must be optimize or evaluate_policy")
    from pathwise_solver import solve_pathwise
    payload=dict(data)
    payload["time_limit_seconds"]=3600
    result=solve_pathwise(payload)
    if "policy" in result:
        result["validation"]=check_policy(payload,result)
        if not result["validation"]["passed"]:
            raise ValueError("Invalid policy: " + str(result["validation"]["errors"]))
    else:
        result["validation"]={"passed":False,"reason":"No feasible policy returned; infeasibility/nonexistence and search certificates are not candidate policies."}
    return result

if __name__=="__main__":cli(solve)
