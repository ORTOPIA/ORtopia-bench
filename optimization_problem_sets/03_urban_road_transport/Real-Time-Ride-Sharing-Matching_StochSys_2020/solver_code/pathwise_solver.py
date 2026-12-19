"""Pathwise policy optimization, with proofs rather than a mean-reward substitute.

Exact homogeneous-case policy and finite indistinguishable-path obstructions.
A search that finds neither returns Inconclusive, never Optimal.
"""
from functools import lru_cache
import itertools
import time
from solver_support import number, unique


def solve_pathwise(data):
    types = unique(data["driver_types"],"driver_types")
    passengers = unique(data["passenger_types"],"passenger_types")
    horizon = number(data["horizon"],"horizon",0,strict=True)
    weight = [[number(data["weight"][i][j],"weight",0) for j in passengers] for i in types]
    initial = tuple(number(data["initial_drivers"][i],"initial_drivers",0,integer=True) for i in types)
    periods = []
    previous = 0
    for raw in data["periods"]:
        start = number(raw["start"],"start",0)
        end = number(raw["end"],"end",start,strict=True)
        if start != previous:
            raise ValueError("Periods must partition [0,horizon]")
        previous = end
        rate = [number(raw["passenger_arrival"][j],"passenger_arrival",0) for j in passengers]
        driver = [number(raw["driver_arrival"][i],"driver_arrival",0) for i in types]
        abandon = [number(raw["abandonment"][i],"abandonment",0) for i in types]
        pickup = [[number(raw["pickup_time"][i][j],"pickup_time",0) for j in passengers] for i in types]
        patience = []
        for j in passengers:
            vals = [(number(a,"patience",0),number(p,"probability",0)) for a,p in raw["patience_distribution"][j]]
            if abs(sum(p for a,p in vals)-1)>1e-9:
                raise ValueError("Patience probabilities must sum to one")
            patience.append([(a,p) for a,p in vals if p>0])
        periods.append(dict(start=start,end=end,rate=rate,driver=driver,abandon=abandon,pickup=pickup,patience=patience))
    if previous != horizon:
        raise ValueError("Periods must cover horizon")
    active = [(i,j) for i in range(len(types)) for j in range(len(passengers))
              if weight[i][j]>0 and any(p["rate"][j]>0 and any(a>=p["pickup"][i][j] for a,prob in p["patience"][j]) for p in periods)]
    if not active:
        return {"status":"UniversalOptimalPolicy","objective_value":0.0,
                "policy":{"name":"reject_all"},"proof":"No positive-reward acceptable passenger can arrive.",
                "verification":{"passed":True,"criterion":"for every primitive sample path"}}
    reachable_rewards = {weight[0][j] for j in range(len(passengers))
                         if any(p["rate"][j]>0 and any(a>=p["pickup"][0][j] for a,prob in p["patience"][j]) for p in periods)}
    if len(types)==1 and len(reachable_rewards)==1 and min(reachable_rewards)>0:
        return {"status":"UniversalOptimalPolicy","objective_value":None,
                "policy":{"name":"accept_positive_available","driver_type":types[0]},
                "reward_per_success":weight[active[0][0]][active[0][1]],
                "proof":"06_逐路径最优与不存在性.txt: homogeneous work-conserving comparison under the same Poisson time changes.",
                "value_semantics":"The optimum is a random path reward, not a scalar expectation. The returned single nonanticipative policy dominates every feasible policy on every primitive path.",
                "verification":{"passed":True,"single_driver_type":True,"equal_positive_match_weights":True,
                                "hidden_current_patience_unused":True,"criterion":"for every primitive sample path"}}
    deadline = time.monotonic()+number(data.get("time_limit_seconds",60),"time_limit_seconds",0,strict=True)
    max_depth = number(data.get("path_search_depth",4),"path_search_depth",1,integer=True)
    checked = 0
    # Each family has the same observable first passenger and initial state.
    # All unlisted arrivals and all abandonment clocks have no jumps on the
    # finite interval: this has positive probability for the supplied rates.
    for period_index,p in enumerate(periods):
        variants = [(j,a) for j in range(len(passengers)) if p["rate"][j]>0 for a,prob in p["patience"][j]]
        for first_j in range(len(passengers)):
            if p["rate"][first_j]<=0:
                continue
            choices = {0}|{i+1 for i,q in enumerate(initial) if q}
            constraints = []
            for depth in range(1,max_depth+1):
                for first_a,_ in p["patience"][first_j]:
                    for suffix in itertools.product(variants,repeat=depth-1):
                        if time.monotonic()>=deadline:
                            return inconclusive(checked,"time limit")
                        events = ((first_j,first_a),)+suffix
                        @lru_cache(None)
                        def best(k,state):
                            if k==len(events):
                                return 0.0
                            j,a = events[k]
                            result = best(k+1,state)
                            for i,q in enumerate(state):
                                if q and a>=p["pickup"][i][j]:
                                    nxt = list(state);nxt[i]-=1
                                    result=max(result,weight[i][j]+best(k+1,tuple(nxt)))
                            return result
                        optimum = best(0,initial)
                        scores = {0:best(1,initial)}
                        for action in choices | {i+1 for i,q in enumerate(initial) if q}:
                            if action==0:continue
                            i=action-1
                            accepted=first_a>=p["pickup"][i][first_j]
                            nxt=list(initial);nxt[i]-=int(accepted)
                            scores[action]=(weight[i][first_j] if accepted else 0)+best(1,tuple(nxt))
                        optimal_actions={a for a,s in scores.items() if abs(s-optimum)<=1e-10}
                        checked+=1
                        new_choices=choices & optimal_actions
                        if new_choices!=choices:
                            constraints.append({"events":[{"passenger_type":passengers[j],"patience":a} for j,a in events],
                                                "path_optimum":optimum,
                                                "best_reward_by_first_action":{str(a):s for a,s in scores.items()},
                                                "required_first_actions":sorted(optimal_actions)})
                            choices=new_choices
                        if not choices:
                            return {"status":"NoUniversalOptimizer","objective_value":None,
                                    "criterion":"one nonanticipative policy optimal for every primitive sample path",
                                    "certificate":{"period_index":period_index,"initial_drivers":dict(zip(types,initial)),
                                    "first_observation":{"passenger_type":passengers[first_j],
                                    "time":p["start"]+(p["end"]-p["start"])/4},
                                    "action_encoding":{"0":"reject",**{str(i+1):t for i,t in enumerate(types)}},
                                    "indistinguishable_path_constraints":constraints,
                                    "intersection_of_required_first_actions":[],
                                    "path_support":"All listed passenger types have positive rate and all patience atoms positive probability. Place later events strictly after the common first event within this period. No other arrivals or abandonment jumps."},
                                    "verification":{"passed":True,"finite_path_dynamic_programming":True,
                                                    "empty_intersection":True,"randomization_cannot_resolve":True},
                                    "paths_checked":checked,
                                    "proof":"Each path individually admits its benchmark through a deterministic nonanticipative policy. No common first action, or distribution of first actions, can attain every benchmark. Hence no universally optimal policy exists for the ORIGINAL model."}
    return inconclusive(checked,"finite path-search depth exhausted")


def inconclusive(checked,reason):
    return {"status":"Inconclusive","objective_value":None,"paths_checked":checked,
            "termination_reason":reason,
            "limitation":"Neither a universal policy nor a nonexistence certificate was found. Increase path_search_depth/time limit; do not interpret this as optimality, existence, or infeasibility.",
            "verification":{"passed":False}}
