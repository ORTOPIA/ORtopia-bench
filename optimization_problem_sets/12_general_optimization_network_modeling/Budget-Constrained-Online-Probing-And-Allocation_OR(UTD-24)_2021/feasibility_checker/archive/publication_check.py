"""Check the submitted actions, budgets, primary certificates and Bellman tables in memory."""
import json
import math
from fractions import Fraction

class CandidateViolation(ValueError):
    """A submitted action, identity or certificate failed a mathematical check."""


def require(condition, message):
    if not condition:
        raise CandidateViolation(message)

def equivalent(a,b):
    if isinstance(a,bool) or isinstance(b,bool):
        return type(a)==type(b) and a==b
    if isinstance(a,(float,int)) and isinstance(b,(float,int)):
        return math.isclose(a,b,rel_tol=1e-9,abs_tol=1e-8)
    if isinstance(a,dict) and isinstance(b,dict):
        return a.keys()==b.keys() and all(equivalent(a[k],b[k]) for k in a)
    if isinstance(a,list) and isinstance(b,list):
        return len(a)==len(b) and all(equivalent(x,y) for x,y in zip(a,b))
    return type(a)==type(b) and a==b

def probing_arrays(data):
    import numpy as np
    n=data['n'];seed=data['metadata']['seed']
    if (data['T'],data['m'],data['B_h'],data['B_p'])!=(2,2,1,2) or type(n)!=int or n<2 or data['w']!={'constant':1,'cardinality':n}:raise ValueError('invalid unit-weight market')
    if data['reward_law']!={'encoding':'strict_signed_two_point_support_by_public_type','seed':seed} or data['public_type_law']!={'kind':'independent','probability_encoding':'positive_dyadic_counts_v1'}:raise ValueError('invalid distribution law')
    tr=data['trajectory'];jj=tr['public_type'];kk=tr['subtype']
    if len(jj)!=2 or len(kk)!=2 or any(type(x)!=int or not 1<=x<=n for x in jj) or any(x not in (1,2) for x in kk):raise ValueError('invalid positive-mass observations')
    den=1<<(2*n-1).bit_length();i=np.arange(n,dtype=np.int32);counts=den//n+((i+seed)%n < den%n)
    if counts.min()<=0 or int(counts.sum())!=den:raise ValueError('invalid dyadic probabilities')
    tick=((i+seed)%n).astype(float)/den
    return counts.astype(float)/den,np.stack([-2.-tick,4.+3.*tick],axis=1)

def certify_market(data,report):
    import numpy as np
    import zlib,base64,math
    from pathlib import Path
    p,reward=probing_arrays(data);n=len(p)
    if 'instance_id' in report:require(report['instance_id']==data['metadata']['instance_id'],'wrong instance')
    v=report['variables'];given=v['full_primary_certificates'];require(len(given)==2,'two primary Eq. (7) certificates required')
    def provider(t,h,b,left):
        cert=given[2-t];require((cert['t'],cert['hire_budget'],cert['probe_budget'])==(t,h,b),'policy budget or index differs')
        unpack=lambda s:np.frombuffer(zlib.decompress(base64.b64decode(s,validate=True)),dtype='<f8')
        x=unpack(cert['primal']);y=unpack(cert['dual']);tol=2e-8;require(x.size==7*n and y.size==2+3*n and np.isfinite(x).all() and np.isfinite(y).all() and (x>=-tol).all(),'full finite certificate')
        a=x[:n];probe=x[n:2*n];rej=x[2*n:3*n];ka=x[3*n:5*n].reshape(n,2);kr=x[5*n:].reshape(n,2);pi=y[2:2+n];eta=y[2+n:].reshape(n,2)
        require(a.sum()+ka.sum()<=h+tol and probe.sum()<=b+tol and np.max(abs(a+probe+rej-t*p))<tol and np.max(abs(ka+kr-.5*probe[:,None]))<tol,'all original primal budgets and type balances')
        require(min(y[:2])>=-tol and (pi>=-tol).all() and (eta>=-tol).all() and (y[0]+pi>=reward.mean(axis=1)-tol).all() and (y[1]+pi-.5*eta.sum(axis=1)>=-tol).all() and (y[0]+eta>=reward-tol).all(),'all original dual inequalities')
        obj=float(np.dot(a,reward.mean(axis=1))+(ka*reward).sum());bound=float(h*y[0]+b*y[1]+t*np.dot(p,pi))
        require(abs(obj-bound)<2e-7 and abs(obj-cert['objective'])<2e-7,'primary primal and dual bound')
        return cert,x
    return p, reward, provider


def exact(record):
    value = Fraction(int(record["numerator"]), int(record["denominator"]))
    require(equivalent(record["value"], float(value)), "Incorrect rational display")
    return value


def scores(row, values):
    actual = row["action_values"]
    require(set(actual) == set(values), "Incomplete action values")
    for action, x in values.items():
        require(exact(actual[action]) == x, "Bellman action value mismatch")
    best = row["optimal_action"]
    value = exact(row["value"])
    require(value == values[best] and all(value >= q for q in values.values()), "Bellman inequality violated")
    return value


def check_table(data, v, q, r):
    # Check the supplied states and all incoming identities. The table must
    # contain exactly the states reachable from the starting budgets.
    dp = v["offline_conditional_dp"]
    public = data["trajectory"]["public_type"]
    states = {(a["t"], a["b_h"], a["b_p"]):a for a in dp["states"]}
    require(len(states) == len(dp["states"]), "Duplicate Bellman state")
    root = data["T"], data["B_h"], data["B_p"]
    reachable = {root}
    todo = [root]
    while todo:
        t,h,b = todo.pop()
        a = states[t,h,b]
        if not t:
            require(exact(a["value"]) == 0 and a["terminal"] is True, "Bad terminal value")
            continue
        j = public[t-1]-1
        require(a["public_type"] == j+1, "Wrong observed type in table")
        def prev(u,w):
            key = t-1,u,w
            if key not in reachable:
                reachable.add(key)
                todo.append(key)
            return exact(states[key]["value"])
        first = {"r":prev(h,b)}
        if h:
            first["a"] = prev(h-1,b) + sum(x*y for x,y in zip(q[j],r[j],strict=True))
        half = a["probe_half_stage"]
        require(len(half) == (len(q[j]) if b else 0), "Incomplete probe table")
        if b:
            first["p"] = 0
            for i, step in enumerate(half):
                require(step["subtype"] == i+1 and exact(step["probability"]) == q[j][i], "Bad probe outcome")
                second = {"r":prev(h,b-1)}
                if h:
                    second["a"] = prev(h-1,b-1) + r[j][i]
                first["p"] += q[j][i]*scores(step,second)
        scores(a,first)
    require(reachable == set(states), "Unexpected Bellman states")
    value = exact(dp["value"])
    require(value == exact(states[root]["value"]) == exact(v["offline_conditional_value_exact"]), "Bad initial value")
    require(equivalent(float(value),v["offline_conditional_value"]), "Bad conditional value")


def check_trace(receipt, t, h, b, p, q, r, j, i):
    # A complete candidate may include a primal/dual primary LP trace.
    # Evaluate its rows and duality gap without launching an optimizer.
    require(receipt["t"] == t and receipt["budgets"] == {"b_h":h,"b_p":b}, "Trace state mismatch")
    x = receipt["variables"]
    y = receipt["dual_or_global_optimality_evidence"]["dual_multipliers"]
    u,w = y["resource_budget"],y["probing_budget"]
    eps = 2e-8
    require(min(u,w) >= -eps, "Invalid budget dual")
    used = probed = obj = 0.0
    bound = h*u + b*w
    for a, chance in enumerate(p):
        id1 = a+1
        f = {tag:x[f"x_j{tag}[{id1}]"] for tag in "apr"}
        require(min(f.values()) >= -eps and abs(sum(f.values())-t*chance) <= eps, "Type balance")
        mean = float(sum(xx*yy for xx,yy in zip(q[a],r[a],strict=True)))
        pi = y[f"public_type_balance[{id1}]"]
        require(pi >= -eps and pi+u >= mean-eps, "Primary acceptance dual")
        used += f["a"]
        probed += f["p"]
        obj += mean*f["a"]
        bound += pi*t*chance
        shadow = 0.0
        for c, (mass, reward) in enumerate(zip(q[a],r[a],strict=True)):
            sub = {tag:x[f"x_jk{tag}[{id1},{c+1}]"] for tag in "ar"}
            require(min(sub.values()) >= -eps and abs(sum(sub.values())-float(mass)*f["p"]) <= eps, "Subtype balance")
            eta = y[f"subtype_balance[{id1},{c+1}]"]
            require(eta >= -eps and eta+u >= float(reward)-eps, "Subtype dual")
            shadow += float(mass)*eta
            used += sub["a"]
            obj += float(reward)*sub["a"]
            if a == j and c == i:
                witness = f, sub
        require(w+pi >= shadow-eps, "Primary probing dual")
    require(used <= h+eps and probed <= b+eps, "Trace budget exceeded")
    require(abs(obj-bound) < 2e-7 and abs(obj-receipt["objective_value"]) < 2e-7, "Primary duality gap")
    return witness


def check(instance_path, solution_path):
    try:
        return check_policy(instance_path, solution_path)
    except CandidateViolation as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)}


def check_policy(instance_path, solution_path):
    d, report = json.loads(instance_path.read_bytes()), json.loads(solution_path.read_bytes())
    require(report["instance_id"] == d["metadata"]["instance_id"], "Incorrect instance")
    require(report.get("status","POLICY_EVALUATED") in ("POLICY_EVALUATED","OPTIMAL","FEASIBLE"), "Policy execution status")
    v = report["variables"]
    traj = d["trajectory"]
    require(v["realized_trajectory"] == traj, "Incorrect realized trajectory")
    market = d["metadata"].get("layout") == "dyadic_two_outcome_probing"
    trace = report.get("solver_metadata", {}).get("paper35_native_trace")
    if market:
        p, rewards, certify = certify_market(d,report)
        labels = list(dict.fromkeys(traj["public_type"]))
        require(v["derived_Z_label_order"] == labels, "Incorrect label order")
        q = {j-1:[Fraction(1,2)]*2 for j in labels}
        r = {j-1:[Fraction(float(x)) for x in rewards[j-1]] for j in labels}
    else:
        p = d["p"]
        q,r = [[[Fraction(str(x)) for x in row] for row in d[key]] for key in ("q","r")]
        labels = list(range(1,d["n"]+1))
        if trace is not None:
            require(len(trace) >= d["T"], "Incomplete primary trace")
    counts = [[0]*len(labels)]
    for observed in traj["public_type"]:
        counts.append(counts[-1].copy())
        counts[-1][labels.index(observed)] += 1
    require(v["derived_Z"] == counts, "Incorrect observed counts")
    T,h,b = d["T"],d["B_h"],d["B_p"]
    actions = v["algorithm2_periods"]
    require(len(actions) == len(v["relaxed_values"]) == T, "Incorrect period count")
    total = Fraction(0)
    for a,step in enumerate(actions):
        t = T-a
        j,i = traj["public_type"][t-1]-1, traj["subtype"][t-1]-1
        budget = {"b_h":h,"b_p":b}
        require(step["t"] == t and step["public_type"] == j+1 and step["subtype"] == i+1, "Wrong observation")
        require(step["before_budgets"] == budget and step["primary_call_ordinal"] == a, "Wrong incoming budget")
        first, second = step["first_scores"],step["second_scores"]
        require(set(first) == set("apr") and min(first.values()) >= -2e-8, "Invalid first-stage scores")
        require(abs(sum(first.values()) - t*p[j]) <= 2e-8, "First-stage type balance")
        require(first["a"] <= h+2e-8 and first["p"] <= b+2e-8, "First-stage budget")
        choose = max("rpa", key=first.get)
        require(step["first_action"] == choose and step["first_action_code"] == "apr".index(choose), "First action conflicts with scores")
        if market:
            _,x = certify(t,h,b,None)
            n = len(p)
            witness = ({z:float(x[m*n+j]) for m,z in enumerate("apr")},
                       {z:float(x[(3+2*m)*n+2*j+i]) for m,z in enumerate("ar")})
        elif trace is not None:
            witness = check_trace(trace[a], t, h, b, p, q, r, j, i)
        if market or trace is not None:
            require(equivalent(witness[0],first), "Primary certificate disagrees with first-stage scores")
        h -= choose == "a"
        b -= choose == "p"
        require(step["half_stage_state"] == {"b_h":h,"b_p":b,"diamond":choose} and step["first_stage_reward"] == 0, "Half-stage mismatch")
        after = None
        if choose == "p":
            require(set(second) == set("ar") and min(second.values()) >= -2e-8, "Invalid probe scores")
            require(abs(sum(second.values()) - first["p"]*float(q[j][i])) <= 2e-8, "Probe subtype balance")
            require(second["a"] + first["a"] <= h+2e-8, "Probe hire budget")
            if market or trace is not None:
                require(equivalent(witness[1],second), "Primary certificate disagrees with probe scores")
            after = max("ra", key=second.get)
            h -= after == "a"
        else:
            require(second is None, "Unexpected second-stage scores")
        require(step["second_action"] == after and step["second_action_code"] == (None if after is None else "ar".index(after)), "Wrong second-stage action")
        require(min(h,b) >= 0 and step["after_budgets"] == {"b_h":h,"b_p":b}, "Wrong final period budget")
        value = r[j][i] if choose == "a" or after == "a" else Fraction(0)
        require(exact(step["realized_reward_exact"]) == value and equivalent(step["realized_reward"],float(value)), "Reward mismatch")
        total += value
        diagnostic = v["relaxed_values"][a]
        require(diagnostic["t"] == t and diagnostic["before_budgets"] == budget and diagnostic["public_type"] == j+1, "Wrong diagnostic state")
        events = diagnostic["optimal_face_events"]
        require(len(events) == len(q[j]), "Incomplete event list")
        for m, event in enumerate(events):
            require(event["subtype"] == m+1 and exact(event["probability"]) == q[j][m], "Event probability")
            tests = event["four_tests"]
            require([test["alternative"] for test in tests] == ["accept","reject","probe_accept","probe_reject"], "Missing alternatives")
            for test in tests:
                require(test["raw_status"] in (2,3) and test["feasible"] is (test["raw_status"] == 2), "Conflicting test result")
                require(test["status"] == {2:"OPTIMAL",3:"INFEASIBLE"}[test["raw_status"]], "Contradictory status")
    require(v["final_budgets"] == {"b_h":h,"b_p":b}, "Incorrect final budgets")
    require(total == exact(v["algorithm2_realized_reward_exact"]), "Incorrect total reward")
    require(equivalent(float(total),v["algorithm2_realized_reward"]) and equivalent(float(total),report["objective_value"]), "Incorrect objective")
    check_table(d,v,q,r)
    return {"passed":True, "policy_reward":float(total), "primary_lp_certificates_checked":bool(market or trace is not None),
            "scope":"Realized actions, scores, transition budgets, rewards and submitted conditional Bellman identities",
            "optimal_face_diagnostics_certified":False, "global_online_policy_optimum":False}
