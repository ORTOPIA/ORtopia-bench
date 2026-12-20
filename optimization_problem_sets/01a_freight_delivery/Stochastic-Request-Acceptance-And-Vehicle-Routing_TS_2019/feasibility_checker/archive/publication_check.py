"""Verify the reachable state, every decision value and the initial optimum."""
from fractions import Fraction
from pathlib import Path
import hashlib
import json

from finite_graph import graph
from input_adapter import to_backend
from nonanticipating import enumerate_actions


def check_road(raw,sol,digest):
    import tempfile
    from collections import Counter
    from fractions import Fraction as F
    region=raw['service_region'];law=raw['request_law'];meta=sol.get('solver_metadata')
    if meta is not None or 'status' in sol:
        assert sol['status']=='OPTIMAL' and meta['raw_status']==2 and meta['input_sha256']==digest
    assert raw['depot']=={'id':'depot'} and raw['early_customers']==[{'id':'mandatory'}]
    assert raw['travel_time']=={'kind':'star_shortest_path','diagonal':0,'hub':'depot'} and region['kind']=='finite_star_road_network'
    assert region['mandatory_spoke_length']==law['time']==1 and law['one_request_per_region']
    radii=[region[side+'_region_spoke_lengths'] for side in ('first','second')]
    counts=[law[side+'_region_frequencies'] for side in ('first','second')]
    assert all(len(a)==len(b) and min(a)>0 and min(b)>0 for a,b in zip(radii,counts))
    rows=sol['variables']['actual_observed_values_by_first_and_second_address'];assert len(rows)==len(radii[0])
    mass=0;value=0;cases=Counter();num=0;rewards_by_pair={}
    for i,x in enumerate(radii[0]):
        row=rows[i];assert type(row) is str and len(row)==len(radii[1])
        for j,y in enumerate(radii[1]):
            # Start at the hub, visit the mandatory leaf, then take each
            # selected leaf excursion once. On this tree these lengths are
            # attained, and every return path must cross each used edge twice.
            expected=2 if 2*(1+x+y)<=raw['working_day_duration'] else int(2*(1+min(x,y))<=raw['working_day_duration'])
            assert row[j] in '012'
            reward=int(row[j])
            assert reward<=expected and rewards_by_pair.setdefault((x,y),reward)==reward
            weight=counts[0][i]*counts[1][j];cases[(x,y)]+=weight;mass+=weight;value+=weight*reward;num+=1
    attained=F(value,mass);assert abs(F(sol['objective_value'])-attained)<F(1,10**8)
    ids=meta['road_type_ids'] if meta is not None else ['depot','mandatory']+['F'+str(x) for x in sorted(set(radii[0]))]+['G'+str(x) for x in sorted(set(radii[1]))]
    r={'depot':0,'mandatory':1};r.update({'F'+str(x):x for x in set(radii[0])});r.update({'G'+str(x):x for x in set(radii[1])})
    assert set(ids)==set(r) and ids[:2]==['depot','mandatory']
    compact={'metadata':raw['metadata'],'service_region':{'kind':'finite','locations':ids},'early_customers':raw['early_customers'],
       'depot':raw['depot'],'working_day_duration':raw['working_day_duration'],'base_wait_duration':raw['base_wait_duration'],
       'travel_time':{'kind':'table','values':{a:{b:0 if a==b else r[a]+r[b] for b in ids} for a in ids}},
       'request_law':{'kind':'finite_trajectory_pmf','trajectories':[{'probability':str(F(weight,mass)),'requests':[
          {'time':1,'location':{'id':'F'+str(x)}},{'time':1,'location':{'id':'G'+str(y)}}]} for (x,y),weight in sorted(cases.items())]}}
    with tempfile.TemporaryDirectory() as tmp:
        inp=Path(tmp)/'instance.json';result=Path(tmp)/'solution.json';inp.write_text(json.dumps(compact),encoding='utf8')
        adapted=dict(sol) if meta is None else dict(sol,solver_metadata=dict(meta,input_sha256=hashlib.sha256(inp.read_bytes()).hexdigest()))
        result.write_text(json.dumps(adapted),encoding='utf8')
        formal=check(inp,result,conditional=True)
    by_address=formal.pop('conditional')
    for (x,y),reported in rewards_by_pair.items():
        obs=tuple(sorted((ids.index('F'+str(x)),ids.index('G'+str(y)))))
        assert by_address[obs]==reported
    assert formal['passed'] and F(formal['exact_objective'])==attained
    return dict(passed=True,feasibility_passed=True,optimality_passed=formal['optimality_passed'],objective=float(attained),source_observation_states_lower_bound=num,source_bellman_rows_lower_bound=num,
         native_type_states=formal['states'],native_type_actions=formal['actions'],exact_objective=str(attained))


def check(instance_path, solution_path, conditional=False):
    raw = Path(instance_path).read_bytes()
    data = json.loads(raw)
    solution = json.loads(Path(solution_path).read_bytes())
    digest = hashlib.sha256(raw).hexdigest()
    if data.get('source_family')=='one_vehicle_two_address_regions':return check_road(data,solution,digest)
    name = data['metadata']['instance_id']
    if "status" in solution:
        meta = solution["solver_metadata"]
        if (solution["instance_id"] != name or meta["input_sha256"] != digest
                or solution["status"] != "OPTIMAL" or meta["raw_status"] != 2 or meta["sol_count"] < 1):
            raise ValueError("Expected the optimal native policy for this input")
    reachable, edges = graph(data)
    decisions = {}
    oracle = enumerate_actions(to_backend(data))
    remaining = set(reachable)
    checks = 0
    tolerance = Fraction(1, 10**8)
    for row in solution["variables"]["policy"]:
        epoch, place, t, assigned, observed = row["state"]
        state = (epoch, place, t, tuple(assigned), tuple(observed))
        if state not in remaining:
            raise ValueError("Unexpected or duplicate decision state")
        remaining.remove(state)
        expected = oracle(*state[1:])
        if "actions" in row:
            actual = {(tuple(a["accepted"]), a["destination"]): Fraction(a["q_value"])
                      for a in row["actions"]}
            if (expected.keys() != actual.keys() or len(actual) != len(row["actions"])
                    or any(abs(value - actual[action]) > tolerance for action, value in expected.items())):
                raise ValueError("The set of feasible actions or an action value is incorrect")
        accepted, dest = row["decision"]
        best = max(expected.values())
        action = (tuple(accepted), dest)
        if type(dest) is not int or any(type(i) is not int for i in accepted) or action not in expected:
            raise ValueError("The declared policy selects an inadmissible action")
        decisions[state] = (action, row, best)
        checks += len(expected)
    if remaining:
        raise ValueError("Missing reachable decision states")
    actual = {}
    for index in reversed(range(len(reachable))):
        action, row, best = decisions[reachable[index]]
        continuation = dict(edges[index])[action]
        value = Fraction(len(action[0])) + sum(prob * actual[child] for child,prob in continuation)
        if value > best:
            raise ArithmeticError("Policy beats the optimal Bellman value")
        if "value" in row and abs(Fraction(row["value"]) - value) > tolerance:
            raise ValueError("Policy state value differs from its selected action and continuations")
        actual[index] = value
    root = actual[0]
    best = max(oracle(*reachable[0][1:]).values())
    by_observation={}
    if conditional:
        first=decisions[reachable[0]][0]
        for child,_ in dict(edges[0])[first]:
            obs=reachable[child][-1]
            assert len(obs)==2 and obs not in by_observation
            by_observation[obs]=actual[child]
    valid_report = "objective_value" not in solution or abs(root - Fraction(solution["objective_value"])) <= tolerance
    return dict(passed=valid_report, feasibility_passed=True, optimality_passed=root==best,
                **({'conditional':by_observation} if conditional else {}),
                states=len(reachable), actions=checks, objective=float(root), exact_objective=str(root),
                policy_upper_bound=str(best), issues=[] if valid_report else ["Incorrect expected reward"])
