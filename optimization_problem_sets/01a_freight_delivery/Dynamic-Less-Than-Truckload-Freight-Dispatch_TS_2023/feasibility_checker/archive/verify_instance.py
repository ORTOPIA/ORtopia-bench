"""Verify the printed finite Bellman equalities, all physical actions, and rational witness."""
import hashlib
import json
from fractions import Fraction as F
from physical import compile_physical


def require(test,msg):
    if not test:raise ValueError(msg)
def state(day,sparse):return (day,tuple(sorted(tuple(x) for x in sparse)))
def file_sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def verify(inp,sol):
    x=json.loads(inp.read_bytes());s=json.loads(sol.read_bytes())
    require(s["status"]=="OPTIMAL" and s["solver_metadata"]["raw_status"]==2,"No native optimum")
    require(s["instance_id"]==x["metadata"]["instance_id"] and s["solver_metadata"]["instance_sha256"]==file_sha(inp),
            "Input identity differs")
    days,graph,hits=compile_physical(x)
    supplied=[[tuple(tuple(q) for q in pattern) for pattern in rows] for rows in x["plans"]]
    require(len(days)==len(supplied) and all(len(actual)==len(set(actual)) and set(actual)==set(expected) for actual,expected in zip(supplied,days)),"A feasible combination of the supplied two next terminals is absent or extra")
    rr=s["variables"]["state_values_and_policy"]
    ordered=[state(r["day"],r["inventory"]) for r in rr]
    require(len(set(ordered))==len(ordered) and set(ordered)==set(graph),"Lost or spurious reachable states")
    values={k:F(r["exact_value"]) for k,r in zip(ordered,rr)}
    strict=0;ties=0;count=0;max_error=F(0);chosen_transfers=0
    for st,r in zip(ordered,rr):
        provenance=graph[st]
        max_error=max(max_error,abs(F(r["native_value"])-values[st]))
        matched={};greedy=[]
        for row in r["options"]:
            plan=row["plan"];pattern=supplied[st[0]][plan]
            require(pattern not in matched and pattern in provenance,"Duplicate or invalid flow")
            reward,targets=provenance[pattern]
            native_targets={ordered[j]:F(p) for j,p in row["successors"]}
            require(targets==native_targets and len(targets)==len(row["successors"]),"Transition law differs")
            require(reward==F(row["reward"]),"Revenue or penalty differs")
            slack=values[st]-reward-F(x["gamma"])*sum(prob*values[k] for k,prob in targets.items())
            require(slack==F(row["slack"]) and slack>=0,"Exact rational Bellman inequality fails")
            if slack==0:greedy.append(plan)
            matched[pattern]=slack
        require(set(matched)==set(provenance) and r["chosen_plan"] in greedy,"Incomplete actions or unattained value")
        if any(matched.values()):strict+=1
        if len(greedy)>1:ties+=1
        if any(j!=d for i,j,d,l,qty in supplied[st[0]][r["chosen_plan"]]):chosen_transfers+=1
        count+=len(matched)
    root=state(0,x["initial_observed"])
    exact=values[root]
    require(ordered[s["variables"]["observed_initial_index"]]==root and exact==F(s["variables"]["exact_initial_value"])
            and abs(F(s["objective_value"])-exact)<F(1,10**8) and max_error<F(1,10**8),"Observed S0 objective differs")
    require(count==s["solver_metadata"]["rows"] and len(graph)==s["solver_metadata"]["columns"],"Trivial or incomplete finite benchmark")
    return dict(instance_id=s["instance_id"],size=x["metadata"].get("size"),scale=x["metadata"].get("scale"),
                n=x["n"],T=x["T"],states=len(graph),action_rows=count,strict_decisions=strict,multiple_optimum_states=ties,
                optimal_transfer_states=chosen_transfers,physical_events=hits,exact_observed_initial=str(exact),
                native_objective=s["objective_value"],maximum_native_value_error=str(max_error),
                verified_all_exact_bellman_inequalities=True,verified_attaining_action_everywhere=True,
                all_terminal_alternatives_and_hold_verified=True,input_sha256=file_sha(inp),solution_sha256=file_sha(sol))
