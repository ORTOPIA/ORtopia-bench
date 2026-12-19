
import copy
from collections import deque
from solver_support import CHECKS, cli, number, unique
from model_impl import solve as run_model

def solve(data):
    if data.get("layered_circuit"):
        from circuit_layers import solve_circuit_layers
        return solve_circuit_layers(data)
    data=copy.deepcopy(data)
    if data.get("initial_mapping"):raise ValueError("Initial mapping is a decision in this core model")
    Q=unique(data["sets"]["Q"],"Q");V=unique(data["sets"]["V"],"V")
    if len(Q)>len(V):raise ValueError("Too few hardware vertices")
    edges=[tuple(map(str,e)) for e in data["hardware_edges"]]
    arcs=set(edges)|{(j,i) for i,j in edges}
    adjacency={i:set() for i in V}
    for i,j in arcs:
        if i not in adjacency or j not in adjacency or i==j:raise ValueError("Invalid hardware edge")
        adjacency[i].add(j)
    distances={}
    for start in V:
        dist={start:0};todo=deque([start])
        while todo:
            i=todo.popleft()
            for j in adjacency[i]:
                if j not in dist:dist[j]=dist[i]+1;todo.append(j)
        if len(dist)!=len(V):raise ValueError("Hardware graph must be connected")
        distances[start]=dist
    data["d_H"]=distances
    lam=number(data["lambda_weight"],"lambda",0)
    if lam>1:raise ValueError("lambda must not exceed one")
    for i in V:number(data["single_qubit_costs"][i],"single_qubit_costs",0)
    cross={}
    for i,j in arcs:
        number(data["two_qubit_costs"][i][j],"directed two_qubit_cost",0)
        cross.setdefault(i,{})[j]={}
        for k in (adjacency[i]-{j})|(adjacency[j]-{i}):
            ratio=number(data["error_rate_ratios"][i][j][k],"error_rate_ratio",0)
            cross[i][j][k]=max(0,(ratio-1)*data["single_qubit_costs"][k])
    data["crosstalk_costs"]=cross
    if not data["layers"]:raise ValueError("Need at least one layer")
    for layer in data["layers"]:
        ids=[str(q) for pair in layer for q in pair]
        if len(ids)!=len(set(ids)) or any(q not in Q for q in ids):raise ValueError("Gates in one layer must use distinct valid qubits")
    result=run_model(data)
    if result.get("objective_value") is not None:
        placements=[result["placement"][t] for t in sorted(result["placement"])]
        swap=sum(distances[a[q]][b[q]] for a,b in zip(placements,placements[1:]) for q in Q)
        single=sum(data["single_qubit_costs"][p[q]] for p in placements for q in Q)
        two=0;ct=0
        for p,layer in zip(placements,data["layers"]):
            for q,r in layer:
                i,j=p[str(q)],p[str(r)]
                two+=data["two_qubit_costs"][i][j]
                ct+=sum(cross[i][j].get(p[k],0) for k in Q)
        obj=(1-lam)*swap+lam*(single+two+ct)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-result["objective_value"]),
            "passed":abs(obj-result["objective_value"])<1e-5}
    if CHECKS and CHECKS[-1].get("has_incumbent"):
        result["validation"] = CHECKS[-1]["full_constraint_validation"]
        result["decision_values"] = CHECKS[-1]["primal_values"]
    return result

if __name__=="__main__":cli(solve)
