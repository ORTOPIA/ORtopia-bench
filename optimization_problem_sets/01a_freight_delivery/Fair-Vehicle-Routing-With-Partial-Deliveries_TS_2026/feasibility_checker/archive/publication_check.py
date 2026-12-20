"""Independently verify a submitted route cover on an integral two-point IID demand family."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

@lru_cache(maxsize=32)
def optimum(raw):
    d=json.loads(raw);n=d["customer_count"];mat=d["directed_cost"]
    if isinstance(mat,dict):
        assert type(n)==int and n>=4 and mat['encoding']=='directed_ring_with_depot_detours'
        assert type(mat['other_arc_detour_penalty']) is int and mat['other_arc_detour_penalty']>0
        assert all(len(mat[k])==n and all(type(v) is int and v>=0 for v in mat[k]) for k in ('inbound','outbound','clockwise','counterclockwise'))
    else:
        assert type(n)==int and n>=1 and len(mat)==n+1
        assert all(len(row)==n+1 and all(type(v)==int and v>=0 for v in row) for row in mat)
    law=[(v,F(p)) for v,p in d["iid_demand"]];cap=d["vehicle_capacity"];target=F(d["minimum_collective_fill"])
    assert len(law)==2 and law[0][0]!=law[1][0] and sum(p for _,p in law)==1 and d['demand_distribution_scope']=='independent_identical'
    assert type(cap)==int and cap>0 and all(type(v)==int and v>=cap and p>0 for v,p in law) and 0<target<=1
    slopes={1:sum(p/v for v,p in law)};max_length=0
    @lru_cache(None)
    def check_integral(length,remaining):
        if length==1:return True
        for demand,_ in law:
            tail=remaining/(1+demand*slopes[length-1])
            if tail.denominator!=1 or not check_integral(length-1,tail):return False
        return True
    for k in range(1,(min(n,3) if n > 15 else n)+1):
        if k>1:slopes[k]=sum(p/(demand+1/slopes[k-1]) for demand,p in law)
        if cap*slopes[k]<target:break
        if not check_integral(k,F(cap)):raise ValueError('outside the verified integer-delivery family')
        max_length=k
    if max_length==0:raise ValueError('no admitted route')
    if isinstance(mat,dict):
        if max_length!=2:raise ValueError('Expected exactly two admitted lengths')
        return max_length,ring_bound(mat,n)
    if n > 15:
        if max_length > 2:
            raise ValueError("Large cover verification requires a single- or two-stop route family")
        # Starting from one depot tour per customer, a two-stop tour saves
        # the singleton costs minus the cheaper directed ordering. Disjoint
        # customer pairs form exactly a matching, with unmatched singles.
        single = [mat[0][i]+mat[i][0] for i in range(1,n+1)]
        total = sum(single)
        if max_length == 1:
            return max_length, total
        import networkx as nx
        graph = nx.Graph()
        graph.add_nodes_from(range(1,n+1))
        for i,j in combinations(range(1,n+1),2):
            pair = min(mat[0][i]+mat[i][j]+mat[j][0], mat[0][j]+mat[j][i]+mat[i][0])
            saving = single[i-1]+single[j-1]-pair
            if saving > 0:
                graph.add_edge(i,j,weight=saving)
        matching = nx.max_weight_matching(graph)
        optimum_cost = total - sum(graph[i][j]["weight"] for i,j in matching)
        return max_length, optimum_cost
    # Held--Karp minimum directed tour for every admitted customer subset.
    ending={};cost={};cost_by_first={j:[] for j in range(n)}
    for k in range(1,max_length+1):
        for group in combinations(range(n),k):
            mask=sum(1<<j for j in group)
            for j in group:
                prev=mask^(1<<j)
                ending[mask,j]=min(ending[prev,z]+mat[z+1][j+1] for z in group if z!=j) if prev else mat[0][j+1]
            val=min(ending[mask,j]+mat[j+1][0] for j in group);cost[mask]=val
            for j in group:cost_by_first[j].append((mask,val))
    best={0:0}
    for mask in range(1,1<<n):
        first=(mask&-mask).bit_length()-1
        best[mask]=min(v+best[mask^sub] for sub,v in cost_by_first[first] if sub&mask==sub)
    return max_length,best[(1<<n)-1]

def directed_cost(cost,i,j,n):
    if isinstance(cost,list):return cost[i][j]
    if i==j:return 0
    if i==0:return cost['outbound'][j-1]
    if j==0:return cost['inbound'][i-1]
    if j-1==i%n:return cost['clockwise'][i-1]
    if i-1==j%n:return cost['counterclockwise'][j-1]
    return cost['inbound'][i-1]+cost['outbound'][j-1]+cost['other_arc_detour_penalty']


def ring_bound(cost,n):
    # Compare the two possible orientations for every pair through the original
    # directed-cost function. Every other pair exceeds its two singleton trips.
    singles=[directed_cost(cost,0,i,n)+directed_cost(cost,i,0,n) for i in range(1,n+1)]
    gain=[]
    for i in range(1,n+1):
        j=1+i%n
        best=min(directed_cost(cost,0,a,n)+directed_cost(cost,a,b,n)+directed_cost(cost,b,0,n)
                 for a,b in ((i,j),(j,i)))
        gain.append(singles[i-1]+singles[j-1]-best)
    def best(start,stop):
        preceding=optimum=0
        for k in range(start,stop):preceding,optimum=optimum,max(optimum,preceding+gain[k])
        return optimum
    return sum(singles)-max(best(0,n-1),gain[-1]+best(1,n-2))


def check(instance_path,solution_path):
    try:
        raw=Path(instance_path).read_bytes();d=json.loads(raw);doc=json.loads(Path(solution_path).read_bytes());s=doc.get('decisions',doc.get('decision_variables',doc.get('solution',doc)))
        routes=s['selected_routes'];n=d['customer_count'];mat=d['directed_cost']
        if not isinstance(routes,list) or not all(isinstance(r,list) and r and all(type(i)==int for i in r) for r in routes):return False
        if sorted(i for r in routes for i in r)!=list(range(1,n+1)):return False
        L,bound=optimum(raw)
        if any(len(r)>L for r in routes):return False
        actual=sum(directed_cost(mat,a,b,n) for r in routes for a,b in zip([0]+r,r+[0]))
        if actual<bound:raise ArithmeticError("Feasible route cost beats its lower bound")
        valid = all(type(row[key]) is not bool and F(row[key])==actual
                    for row in (doc,s) for key in ('objective','objective_value') if key in row)
        return dict(passed=valid,feasibility_passed=True,optimality_passed=actual==bound,
                    objective=actual,verified_lower_bound=bound,
                    issues=[] if valid else ['Objective differs from the submitted route cover'])
    except (ArithmeticError,AssertionError,KeyError,TypeError,ValueError,IndexError,OSError,AttributeError):
        return False
