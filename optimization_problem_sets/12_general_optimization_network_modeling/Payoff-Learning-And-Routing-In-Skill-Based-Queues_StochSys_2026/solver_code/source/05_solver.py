"""Certify the long-run source objective and run finite event traces of both online policies."""
import argparse
import hashlib
import heapq
import json
import math
import random
from collections import deque
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace
import numpy as np
from geometry54 import calculate
from learn54 import Learner
import source_policy54


def adaptive_trace(d,X,horizon):
    n=d["I"]; rates=d["lambda"]; mu=d["mu"]; seed=d["seed"]
    streams={k:random.Random(f"{seed}:{k}") for k in ("arrival","service","route","reward")}
    wait=[deque() for _ in mu]; des=[0]*(n*n); sums=[0]*(n*n); routed=[0]*(n*n); arrived=[0]*n
    policy=Learner(rates,[m-d["epsilon"] for m in mu],X)
    events=[(streams["arrival"].expovariate(rate),0,i) for i,rate in enumerate(rates)]
    heapq.heapify(events)
    while events and events[0][0]<=horizon:
        t,kind,u=heapq.heappop(events)
        if kind==0:
            i=u;arrived[i]+=1
            j=policy.route(i,t,streams["route"]);line=i*n+j;routed[line]+=1
            heapq.heappush(events,(t+streams["arrival"].expovariate(rates[i]),0,i))
            if not wait[j]:
                heapq.heappush(events,(t+streams["service"].expovariate(mu[j]),1,j))
            wait[j].append(line)
        else:
            j=u;line=wait[j].popleft()
            reward=int(streams["reward"].randrange(d["theta_denominator"])<d["theta_numerator"][line])
            policy.observe(line,reward);des[line]+=1;sums[line]+=reward
            if wait[j]:heapq.heappush(events,(t+streams["service"].expovariate(mu[j]),1,j))
    left=[0]*(n*n)
    for queue in wait:
        for h in queue:left[h]+=1
    assert all(routed[h]-des[h]==left[h] for h in range(n*n))
    return {"kind":"one realization, not an expectation","time":horizon,"arrivals":arrived,"first_assignments":routed,
            "completions":des,"payoff":sums,"in_system":left,"completed_learning_level":policy.level}


def original_trace(d,X):
    n=d["I"];rates=list(map(F,d["lambda"]))
    net=SimpleNamespace(I=n,J=n,L=n*n,lam=rates,mu=d["mu"],theta=[F(k,d["theta_denominator"]) for k in d["theta_numerator"]])
    tables=[source_policy54.thresholds(list(map(lambda z:F(int(z)),row)),rates,n) for row in X]
    supports=[[(int(h),int(row[h])) for h in np.flatnonzero(row)] for row in X]
    horizon=40
    sample,trace=source_policy54.simulate(net,tables,supports,(d["alpha"],d["beta"],d["H0"]),horizon,d["seed"],0)
    return {"kind":"one realization, not an expectation","time":horizon,
            "episode_actions":[row['action_id'] for row in trace],
            "episode_reallocated":[row['waiting_reallocated'] for row in trace],
            "completions":sample['D'],"payoff":sample['S'],"arrivals":sample['arrivals']}


def solve(d,limit=3600):
    if 'server_profile' in d:
        from geometry54 import solve_star
        return solve_star(d,limit)
    _,X,cert=calculate(d)
    n=d["I"];x=cert["optimal_flow"]
    loads=[sum(x[j::n]) for j in range(n)]
    limits=[str(sum(F(x[i*n+j],d["mu"][j]-loads[j]) for j in range(n))) for i in range(n)]
    return {"instance_id":d["instance_id"],"size":d["size"],"status":"optimal_long_run_rate",
            "objective_value":float(F(cert["objective_rate"])),"exact_long_run_expected_reward_rate":cert["objective_rate"],
            "original_algorithm_1":{"long_run_expected_rate":cert["objective_rate"],"uniform_queue_exponential_moment":True,
                "normalized_server_constraints":"limsup <= capacity","literal_7_and_all_time_8":"not certified for UCB with reallocation",
                "time_40_sample":original_trace(d,X)},
            "attaining_admissible_online_policy":{"name":"adaptive FCFS with fixed initial assignments and vanishing exploration",
                "constraint_7_limit_by_type":limits,"constraint_8":"all real t>=0 and all selected Bernoulli means",
                "true_payoffs_hidden_from_policy":True,"time_40_sample":adaptive_trace(d,X,40)},
            "auxiliary_lp":cert,"native_optimize_calls":0,
            "finite_time_objective":"No exact finite-horizon maximization or expected reward was computed; paths are illustrative."}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--instance",required=True,type=Path);p.add_argument("--output",required=True,type=Path)
    p.add_argument('--time-limit',type=int,default=3600)
    a=p.parse_args()
    if not 0<a.time_limit<=3600:p.error('time limit must be in (0,3600]')
    v=solve(json.loads(a.instance.read_text("utf8")),a.time_limit)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(v,indent=2)+"\n",encoding="utf8")

