
import math
from solver_support import cli, number, CHECKS
from model_impl import solve as run_model

def solve(data):
    if data.get("paired_road_corridor"):
        from paired_corridor import solve_corridor
        return solve_corridor(data)
    p=data["parameters"];loc=data["locations"]
    if len(loc)<2:raise ValueError("Published JOCR-R requires a nontrivial truck tour")
    coords=[(number(l["A_l"],"A_l"),number(l["B_l"],"B_l")) for l in loc]
    if len(set(coords))!=len(coords):raise ValueError("Coordinates must be distinct")
    for key in ("C_D1","C_D2","C_T"):number(p[key],key,0)
    number(p["K"],"K",2,integer=True);number(p["G"],"G",0,integer=True)
    if len(p["F_l"])!=len(loc):raise ValueError("F_l must cover every location")
    for v in p["F_l"]:number(v,"F_l",0)
    result=run_model(data)
    if result.get("objective_value") is not None:
        vals=CHECKS[-1]["primal_values"]
        assignments={};arcs=[]
        for key,v in vals.items():
            if key.startswith("x[") and v>0.5:
                i,j=map(int,key[2:-1].split(","));assignments[i]=j
            if key.startswith("y[") and v>0.5:arcs.append(tuple(map(int,key[2:-1].split(","))))
        drone=sum(math.dist(coords[i],coords[j]) for i,j in assignments.items())
        truck=sum(abs(coords[i][0]-coords[j][0])+abs(coords[i][1]-coords[j][1]) for i,j in arcs)
        obj=p["C_D1"]*vals["g"]+2*p["C_D2"]*drone+p["C_T"]*truck
        result.update(assignments=assignments,truck_arcs=arcs,drone_count=vals["g"])
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-result["objective_value"]),
            "passed":abs(obj-result["objective_value"])<1e-5}
    if CHECKS and CHECKS[-1].get("has_incumbent"):
        result["validation"] = CHECKS[-1]["full_constraint_validation"]
        result["decision_values"] = CHECKS[-1]["primal_values"]
    return result

if __name__=="__main__":cli(solve)
