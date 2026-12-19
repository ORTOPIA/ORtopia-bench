"""DSM-R optimization by finite Bellman certificates for the ORIGINAL queue.

The exported policy waits outside the certificate region; it never rejects,
discards, or forcibly matches a participant.  Poisson domination bounds the
Bellman residual on ALL omitted states.  See 06_无限状态误差界.txt for proof.
"""
from functools import lru_cache
import math
import time
import gurobipy as gp
from gurobipy import GRB
from scipy.stats import poisson
from solver_support import number, unique


def solve_average_reward(data):
    names = unique(data["types"], "types")
    d = len(names)
    lam = [number(data["arrival_rate"][i], "arrival_rate", 0, strict=True) for i in names]
    mu = [number(data["patience_rate"][i], "patience_rate", 0, strict=True) for i in names]
    reward = [[number(data["reward"][i][j], "reward") for j in names] for i in names]
    if any(abs(reward[i][j]-reward[j][i]) > 1e-10 for i in range(d) for j in range(d)):
        raise ValueError("Rewards must be symmetric")
    tolerance = number(data.get("absolute_gap", 1e-4), "absolute_gap", 0, strict=True)
    deadline = time.monotonic() + number(data.get("time_limit_seconds", 60), "time_limit_seconds", 0, strict=True)
    max_states = number(data.get("max_certificate_states", 20000), "max_certificate_states", 1, integer=True)
    max_actions = number(data.get("max_certificate_actions", 2000000), "max_certificate_actions", 1, integer=True)
    total_arrival = sum(lam)
    m = sum(a/b for a, b in zip(lam, mu))
    max_mu = max(mu)
    rplus = max(0, max(map(max, reward)))
    if rplus == 0:
        return {"status": "Optimal", "objective_value": 0.0, "lower_bound": 0.0,
                "upper_bound": 0.0, "absolute_gap": 0.0,
                "policy": {"name": "wait"}, "verification": {"passed": True,
                "reason": "All match rewards are nonpositive; waiting attains zero."}}
    # A separate valid upper bound, without replacing the online objective.
    from scipy.optimize import linprog
    pairs = [(i,j) for i in range(d) for j in range(i,d)]
    flow = linprog([-reward[i][j] for i,j in pairs],
                   A_ub=[[int(i == k)+int(j == k) for i,j in pairs] for k in range(d)],
                   b_ub=lam, bounds=(0,None), method="highs")
    flow_upper = float(-flow.fun) if flow.success else rplus*total_arrival/2
    zero = (0,)*d
    history = []
    best = None
    action_count = 0

    def guard():
        if time.monotonic() >= deadline:
            raise TimeoutError("Total optimization time limit reached")

    @lru_cache(None)
    def options(state):
        """Every attainable residual; retain its highest-reward pairing.

        Dominance is exact because transition probabilities depend only on
        the residual state.  Negative edges are kept for the auxiliary LP.
        """
        nonlocal action_count
        guard()
        if not any(state):
            return {zero: (0.0, ())}
        i = next(k for k,n in enumerate(state) if n)
        rest = list(state)
        rest[i] -= 1
        answer = {}
        for residual, (g, actions) in options(tuple(rest)).items():
            keep = list(residual)
            keep[i] += 1
            answer[tuple(keep)] = (g, actions)
        for j in range(i,d):
            if not rest[j]:
                continue
            paired = rest.copy()
            paired[j] -= 1
            for residual, (g, actions) in options(tuple(paired)).items():
                candidate = (g+reward[i][j], actions+((i,j),))
                if residual not in answer or candidate[0] > answer[residual][0]:
                    answer[residual] = candidate
        action_count += len(answer)
        if action_count > max_actions:
            raise TimeoutError("Certificate action resource limit reached")
        return answer

    def states_upto(n, k=d):
        if k == 1:
            yield from ((j,) for j in range(n+1))
        else:
            for j in range(n+1):
                for rest in states_upto(n-j,k-1):
                    yield (j,)+rest

    @lru_cache(None)
    def transition(v):
        q = total_arrival+sum(mu[i]*v[i] for i in range(d))
        terms = []
        for i in range(d):
            nxt = list(v)
            nxt[i] += 1
            terms.append((tuple(nxt),lam[i]/q))
            if v[i]:
                nxt = list(v)
                nxt[i] -= 1
                terms.append((tuple(nxt),mu[i]*v[i]/q))
        return q,terms

    # All states of size < N are certified with their COMPLETE action domain.
    n = number(data.get("initial_certificate_radius", max(4,math.ceil(m)+2)),
               "initial_certificate_radius",2,integer=True)
    termination = "ResourceLimit"
    while True:
        try:
            guard()
            if math.comb(n+d,d) > max_states:
                raise TimeoutError("Certificate state resource limit reached")
            states = list(states_upto(n))
            model = gp.Model("DSM_R_auxiliary_Bellman_certificate")
            model.Params.OutputFlag = 0
            model.Params.Threads = 2
            model.Params.FeasibilityTol = 1e-9
            model.Params.OptimalityTol = 1e-9
            h = {s:model.addVar(lb=-GRB.INFINITY,name="h_"+",".join(map(str,s))) for s in states}
            rho = model.addVar(lb=-GRB.INFINITY,name="average_reward")
            model.addConstr(h[zero] == 0)
            constraints = 0
            for s in states:
                for v,(g,actions) in options(s).items():
                    # Closure for the auxiliary calculation ONLY.  These
                    # boundary actions are not exported to the original model.
                    if sum(v) >= n:
                        continue
                    q,terms = transition(v)
                    model.addConstr(rho/q+h[s]-gp.quicksum(p*h[t] for t,p in terms) >= g)
                    constraints += 1
                guard()
            model.setObjective(rho,GRB.MINIMIZE)
            model.Params.TimeLimit = max(0.001,deadline-time.monotonic())
            model.optimize()
            if model.Status != GRB.OPTIMAL:
                raise TimeoutError("Auxiliary Bellman LP did not finish")
            # The first LP determines the gain but can leave arbitrary slack
            # at transient states.  Its componentwise minimal feasible bias
            # satisfies the Bellman equalities there as well.
            rho.LB = rho.UB = rho.X
            model.setObjective(gp.quicksum(h.values()),GRB.MINIMIZE)
            model.Params.TimeLimit = max(0.001,deadline-time.monotonic())
            model.optimize()
            if model.Status != GRB.OPTIMAL:
                raise TimeoutError("Auxiliary bias LP did not finish")
            bias = {s:var.X for s,var in h.items()}
            baseline = rho.X
            upper_residual = -math.inf
            lower_residual = math.inf
            policy = {}
            for s in states:
                if sum(s) >= n:
                    continue
                best_rate = -math.inf
                best_action = ()
                # Recompute ALL inner Bellman residuals from the returned
                # numbers; certificate validity does not rely on LP optimality.
                for v,(g,actions) in options(s).items():
                    q,terms = transition(v)
                    rate = q*(g+sum(p*bias[t] for t,p in terms)-bias[s])
                    if rate > best_rate:
                        best_rate,best_action = rate,actions
                upper_residual = max(upper_residual,best_rate-baseline)
                lower_residual = min(lower_residual,best_rate-baseline)
                counts = {}
                for i,j in best_action:
                    counts[i,j] = counts.get((i,j),0)+1
                policy[",".join(map(str,s))] = [
                    {"i":names[i],"j":names[j],"count":cnt} for (i,j),cnt in counts.items()]
            span = max(0,max(bias.values()))-min(0,min(bias.values()))
            # Z ~ Pois(m).  A post-event state outside the inner region
            # implies the dominating pre-event Z >= N-1.
            k = n-1
            p0 = float(poisson.sf(k-1,m))
            p1 = m*float(poisson.sf(k-2,m)) if k >= 2 else m
            p2 = m*m*(float(poisson.sf(k-3,m)) if k >= 3 else 1)+p1
            event_tail = total_arrival*p0+max_mu*p1
            people_event_tail = total_arrival*(p1+p0)+max_mu*(p2+p1)
            upper_tail = rplus*people_event_tail/2 + (span+max(0,-baseline)/total_arrival)*event_tail
            lower_tail = (span+max(0,baseline)/total_arrival)*event_tail
            roundoff = 1e-8*(1+abs(baseline)+span)*(1+total_arrival+max_mu*n)
            lower = baseline+min(0,lower_residual)-lower_tail-roundoff
            upper = min(flow_upper,baseline+max(0,upper_residual)+upper_tail+roundoff)
            # The wait policy gives a stronger bound if this certificate is weak.
            if lower < 0:
                selected_policy = {"name":"wait"}
                lower = 0.0
            else:
                selected_policy = {"name":"state_table","actions":policy,"unlisted_state_action":"wait"}
            if upper+roundoff < lower:
                raise ArithmeticError("Inconsistent Bellman certificate")
            record = {"radius":n,"states":len(states),"constraints":constraints,
                      "auxiliary_value":baseline,"bias_span":span,
                      "inner_upper_residual":upper_residual,
                      "inner_lower_residual":lower_residual,
                      "poisson_mean":m,"tail_threshold":k,"event_tail":event_tail,
                      "people_event_tail":people_event_tail,"upper_tail":upper_tail,
                      "lower_tail":lower_tail,"numerical_allowance":roundoff,
                      "lower_bound":lower,"upper_bound":upper,"absolute_gap":upper-lower}
            history.append(record)
            candidate = {"status":"CertifiedBounds","objective_value":None,
                         "lower_bound":lower,"upper_bound":upper,"absolute_gap":upper-lower,
                         "requested_absolute_gap":tolerance,"policy":selected_policy,
                         "certificate":{**record,"bias":{",".join(map(str,s)):v for s,v in bias.items()}},
                         "verification":{"passed":True,"full_state_domain":True,
                         "no_queue_cap":True,"no_participant_discard":True,
                         "unlisted_state_action":"wait","all_inner_actions_checked":True},
                         "value_semantics":"Bounds on the original infinite-state DSM-R supremum; lower bound attained or exceeded by exported policy."}
            if best is None or candidate["absolute_gap"] < best["absolute_gap"]:
                best = candidate
            if best["absolute_gap"] <= tolerance:
                termination = "CertifiedEpsilonOptimal"
                break
            n += max(2,math.ceil(math.sqrt(m+1)))
        except TimeoutError as exc:
            termination = str(exc)
            break
    if best is None:
        return {"status":"ResourceLimit","objective_value":None,"lower_bound":0.0,
                "upper_bound":flow_upper,"absolute_gap":flow_upper,
                "policy":{"name":"wait"},"termination_reason":termination,
                "verification":{"passed":True,"full_state_domain":True,"no_queue_cap":True}}
    best["status"] = "CertifiedEpsilonOptimal" if best["absolute_gap"] <= tolerance else "CertifiedBounds"
    best["termination_reason"] = termination
    best["refinement_history"] = history
    return best
