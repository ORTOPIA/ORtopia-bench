"""Exact objective and action-law evaluation. The private evaluator is separate from the retailer callable."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from decimal import Decimal, localcontext
from policy57 import offer


def remaining_budget(fallback=3600):
    import os, time
    deadline=os.environ.get('BENCHMARK_SOLVE_DEADLINE')
    if deadline is None:return fallback
    remaining=min(float(fallback),float(deadline)-time.time())
    if remaining<=0:raise TimeoutError('Instance solve budget exhausted')
    return remaining


def revenue(ids,r,v):
    return sum((r[i]*v[i] for i in ids),F(0))/(1+sum((v[i] for i in ids),F(0)))


def solve_full_sequence_plan(data, actions, losses, offer):
    """One connected perfect-recall realization plan for all observable histories.

    A child's mass equals its parent's action mass before chance. Nature's
    conditional probabilities multiply only the objective coefficients. The
    nominal full-support MNL law supplies an actual full-horizon objective.
    The separately established nonnegative gaps and their common zero action
    prove the same public policy optimal under any permitted contamination.
    """
    import hashlib
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    horizon = data['T']
    utilities = data['utility_thousandths_private']
    winner = actions.index(offer)
    outcomes = []
    for a, items in enumerate(actions):
        total = 1000 + sum(utilities[i] for i in items)
        for mass in [1000, *(utilities[i] for i in items)]:
            if mass <= 0:
                raise ValueError('A full-support nominal law is required')
            outcomes.append((a, mass / total))
    branch = len(outcomes)
    action_count = len(actions)
    depth_counts = [branch**depth for depth in range(horizon)]
    rows = sum(depth_counts)
    columns = rows * action_count
    # Every nonroot row has exactly one incoming sequence and one outgoing
    # column for each action. Consecutive BFS node numbers give its parent
    # and observation without retaining Python objects for all histories.
    from scipy.sparse import csr_matrix
    if rows > (2**31 - 1) // (action_count + 1):
        raise ValueError('Sequence form exceeds 32-bit sparse array indexing')
    parent = np.arange(rows - 1, dtype=np.int32) // branch
    observed = np.arange(rows - 1, dtype=np.int32) % branch
    actions_by_obs = np.array([a for a, _ in outcomes], dtype=np.int32)
    prob_by_obs = np.array([p for _, p in outcomes])
    chance_reach = np.ones(rows)
    public_reach = np.ones(rows, dtype=bool)
    start = 1
    for width in depth_counts[1:]:
        incoming = slice(start-1, start+width-1)
        nodes = slice(start,start+width)
        chance_reach[nodes] = chance_reach[parent[incoming]] * prob_by_obs[observed[incoming]]
        public_reach[nodes] = public_reach[parent[incoming]] & (actions_by_obs[observed[incoming]] == winner)
        start += width
    if np.min(chance_reach) <= 0:
        raise ValueError('Nominal branch probabilities underflowed')
    indptr = np.arange(rows+1,dtype=np.int32)*(action_count+1)
    indptr[1:] -= 1
    indices = np.empty(indptr[-1],dtype=np.int32)
    indices[:action_count] = np.arange(action_count)
    children = indices[action_count:].reshape(-1,action_count+1)
    children[:,0] = parent*action_count+actions_by_obs[observed]
    outgoing = np.arange(1,rows,dtype=np.int32)*action_count
    for action in range(action_count):
        children[:,1+action] = outgoing+action
    coefficients = np.ones(len(indices))
    coefficients[action_count::action_count+1] = -1
    matrix = csr_matrix((coefficients,indices,indptr),shape=(rows,columns))
    rhs = np.zeros(rows);rhs[0] = 1
    objective = (chance_reach[:,None]*np.array([float(v) for v in losses])).ravel()

    result = linprog(objective, A_eq=matrix, b_eq=rhs, bounds=(0, None), method='highs', options={'time_limit':remaining_budget()})
    if not result.success or abs(result.fun) > 1e-9:
        raise ValueError(f'Full sequence-form solve failed: {result.message}')
    public_plan = np.zeros(columns)
    positive = (np.flatnonzero(public_reach) * action_count + winner).tolist()
    public_plan[positive] = 1
    if np.any(matrix @ public_plan != rhs) or objective @ public_plan != 0:
        raise ValueError('Expanded public policy violates a flow equation or has positive regret')
    if np.max(np.abs(matrix @ result.x-rhs)) > 1e-8 or np.min(result.x) < -1e-8:
        raise ValueError('Native optimal plan failed feasibility verification')
    digest = hashlib.sha256()
    for array,dtype in ((matrix.indptr,'<i8'), (matrix.indices,'<i8'), (matrix.data,'<f8'), (objective,'<f8')):
        digest.update(array.astype(dtype).tobytes())
    return {'status':'OPTIMAL','method':'SciPy HiGHS, full-support uncontaminated MNL environment',
            'variables':matrix.shape[1],'constraints':matrix.shape[0],'nonzeros':matrix.nnz,
            'histories_by_depth':depth_counts,'actions_per_history':action_count,'observations_per_step':branch,
            'nominal_objective':float(result.fun),'public_plan_value_per_listed_column':1,
            'public_plan_nonzero_columns':positive,'matrix_and_nominal_objective_sha256':digest.hexdigest(),
            'scope':'One full-horizon realization plan. Feasible rows are independent of buyer laws. The verified common zero-loss public action certifies all admissible contamination laws.'}



def solve(d):
    n,k,t=d["N"],d["K"],d["T"];assert 0<k<n and t>1
    raw=d["revenue_thousandths"];r=[F(a,1000) for a in raw];v=[F(a,1000) for a in d["utility_thousandths_private"]]
    lo,hi=F(11,20),F(19,20)
    assert len(r)==len(v)==n and all(0<x<=1 for x in r) and all(lo<=x<=hi for x in v)
    assert 0<=d["epsilon_hundredths"]<=d["epsilon_upper_hundredths"]<100
    chosen=offer(raw,k);excluded=[i for i in range(n) if i not in chosen]
    caprelax=max(revenue(chosen+(i,),r,v) for i in excluded)
    lowprice=min(r[i] for i in chosen);highprice=max(r[i] for i in chosen);b=max(r[j] for j in excluded)
    zl=lowprice*k*lo/(1+k*lo);zu=highprice*k*hi/(1+k*hi)
    margin=lo*(lowprice-zl)-hi*(b-zl)
    assert margin>0 and lowprice>zu
    sets=[s for h in range(k+1) for s in combinations(range(n),h)]
    actual=[revenue(s,r,v) for s in sets];top=max(actual);winner=sets[actual.index(top)]
    assert winner==chosen and actual.count(top)==1 and caprelax>top
    first=[sum((r[i] for i in s),F(0))/(1+len(s)) for s in sets]
    anchor=[];gaps=[]
    for i in range(n):
        idx=[j for j,s in enumerate(sets) if i in s]
        vbest=max(first[j] for j in idx);bs=[j for j in idx if first[j]==vbest];assert len(bs)==1
        anchor.append(sets[bs[0]]);gaps.append(top-actual[bs[0]])
    orig=t*sum(gaps,F(0))/n;assert orig>0
    outside=[F(1,1000) if i in chosen else F(1) for i in range(n)]
    rival=max(sets,key=lambda s:revenue(s,r,outside))
    outsidegap=revenue(rival,r,outside)-revenue(chosen,r,outside);assert outsidegap>0
    with localcontext() as ctx:
        ctx.prec=60;t0=Decimal(128*(k+1)**2*n)*Decimal(t).ln()
    multi=t+1>=t0
    if multi:assert k==1 and F(8*k*(k+1)*d["epsilon_upper_hundredths"]*t,100*(t+1))>F(1,2)
    result = {"instance_id":d["instance_id"],"size":d["size"],"status":"optimal","objective_value":0,"TOTE_optimum_exact":"0",
            "policy":{"source":"policy57.offer","uses_public_fields":["revenue_thousandths","K"],"offers_all_periods_zero_based":list(chosen)},
            "typical_benchmark":str(top),"number_of_feasible_assortments":len(sets),"runner_up_gap":str(top-sorted(actual)[-2]),
            "independent_utility_box":[str(lo),str(hi)],"benchmark_box_bounds":[str(zl),str(zu)],
            "uniform_inclusion_margin":str(lowprice-zu),"uniform_exchange_margin":str(margin),
            "revenue_with_best_additional_slot":str(caprelax),"unrestricted_domain_witness":{"v":[str(u) for u in outside],"better_set":list(rival),"positive_gain":str(outsidegap)},
            "historical_protocol_policy":{"phase":"multiple_epochs_action_invariant_under_explicit_total_extensions" if multi else "exact_first_epoch_high_level_prefix",
                "epoch_zero_length_decimal":str(t0),"anchored_offers_at_initialization":[list(s) for s in anchor],"per_anchor_typical_gap":[str(g) for g in gaps],
                "exact_expected_TOTE":str(orig),"lower_bound_post_update_width":str(F(8*k*(k+1)*d["epsilon_upper_hundredths"]*t,100*(t+1))) if multi else None,
                "literal_bisection_or_undefined_full_program_certified":False},"adversary":"all laws allowed by A1/A2","native_optimize_calls":0}

    if d.get("policy_model") == "full_history_sequence_form":
        result["finite_model"] = solve_full_sequence_plan(d, sets, [top-value for value in actual], chosen)
        result["native_optimize_calls"] = 1
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--instance",type=Path,required=True);p.add_argument("--output",type=Path,required=True)
    a=p.parse_args();s=solve(json.loads(a.instance.read_text("utf8")));a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(s,indent=2)+"\n",encoding="utf8")

