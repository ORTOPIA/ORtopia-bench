"""Rebuild the elementary columns and certify the optimum with exact subset DP."""
import json
from pathlib import Path
from columns import compile_data
from independent_check import audit_input, exact_dp, verify

def report_cover(result,value,bound,**metrics):
    if value<bound:raise ArithmeticError("Cover cost beats its exact lower bound")
    valid=all(type(result[key]) in (int,float) and result[key]==value for key in ('objective','objective_value') if key in result)
    return dict(passed=valid,feasibility_passed=True,optimality_passed=value==bound,
                objective=value,exact_objective=value,verified_lower_bound=bound,
                issues=[] if valid else ['Objective differs from the selected tree cover'],**metrics)

def check_ring(raw, data, result):
    """Certify the tree cover and its exact cost independently by weighted matching."""
    from columns import ring_parameters
    import hashlib
    n,rhs,prices=ring_parameters(data)
    # Independently check all possible cyclic separations against the weather law.
    width=data['demand']['joint_distribution']['low_window']
    for distance in range(1,n//2+1):
        overlap=max(0,width-distance)+max(0,width+distance-n)
        if (4*overlap>=3*n)!=(distance==1):raise ValueError('Unexpected admissible route')
    if 'status' in result and (result['input_sha256']!=hashlib.sha256(raw).hexdigest() or result['instance_id']!=data['metadata']['instance_id']):
        raise ValueError('Wrong instance identity')
    hub=prices['depot_satellite'];spokes=prices['spokes'];edges=prices['neighbours']
    visited=bytearray(n);seen_empty=False;cost=0
    names=result['selected_trees']
    if len(names)<rhs:raise ValueError('Tree-count row violated')
    for name in names:
        if not isinstance(name,str) or not name.startswith('t') or not name[1:].isdigit():raise ValueError('Invalid tree ID')
        col=int(name[1:]);cost+=hub
        if name!='t'+str(col).zfill(4) or not 0<=col<=3*n:raise ValueError('Unknown tree')
        if not col:
            if seen_empty:raise ValueError('Duplicate empty tree')
            seen_empty=True;continue
        site=(col-1)%n
        if visited[site]:raise ValueError('Customer covered twice')
        visited[site]=1;cost+=spokes[site]
        if col>n:
            end=(site+1)%n
            if visited[end]:raise ValueError('Duplicate second customer')
            visited[end]=1;cost+=edges[site]+spokes[end]
    if 0 in visited:raise ValueError('Unserved customer')
    def path_savings(start,stop):
        one=two=0
        for i in range(start,stop):two,one=one,max(one,two+hub-edges[i])
        return one
    benefit=max(path_savings(0,n-1),hub-edges[-1]+path_savings(1,n-2))
    exact=n*hub+sum(spokes)-benefit
    return report_cover(result,cost,exact,verified_covered_customers=n,verified_printed_row=rhs)


def check(instance_path, solution_path):
    raw = Path(instance_path).read_bytes()
    result = json.loads(Path(solution_path).read_bytes())
    data = json.loads(raw)
    if isinstance(data['network']['customers'],dict):return check_ring(raw,data,result)
    if "status" not in result:
        built,guard=compile_data(data)
        columns,n,rhs,cover,metrics = audit_input({**data,"derived":built,"valuation_guard":guard})
        optimum,_=exact_dp(columns,n,rhs)
        value=cover(result["selected_trees"])
        return report_cover(result,value,optimum,**metrics)
    if data["metadata"]["instance_id"] != result["instance_id"]:
        raise ValueError("Solution identifier differs from the input")
    return verify(raw,result)
