"""Generate and solve a published P0024 small case.

Run from a checkout using Python with gurobipy and an active license.
The compressed calibration file contains the original inputs used to construct the new small cases.
The default seed and dimension reproduce the published case.
"""
import argparse
import gzip
import importlib.util
import json
import random
import sys
from pathlib import Path
from unittest.mock import patch

def network(d,rng,n):
    old=d["N_D"][0]
    count=d["d_i"][old]
    ds=[f"d{j}" for j in range(1,n+1)]
    weights=[rng.uniform(.8,1.2) for _ in ds]
    population=[int(count*w/sum(weights)) for w in weights]
    population[-1]+=count-sum(population)
    x,y=d["coordinates_km"][old]
    for src in d["N_S"]+d["N_T"]:
        old_cost=d["p_T"][src][old].copy()
        old_cap=d["transport_capacity_tonnes"][src][old]
        for j,number in zip(ds,population):
            ratio=rng.uniform(.90,1.12)
            d["p_T"][src][j]={food:round(cost*ratio,4) for food,cost in old_cost.items()}
            d["transport_capacity_tonnes"][src][j]=old_cap*number/count*1.05
    for key in ("A_proc","A_trans"):
        d[key]=[[src,j] for src,dst in d[key] for j in (ds if dst==old else [dst])]
    d["N_D"]=ds
    d["d_i"]=dict(zip(ds,population))
    for j,num in zip(ds,population):
        d["coordinates_km"][j]=[round(x+rng.uniform(-16,16),3),round(y+rng.uniform(-16,16),3)]
        d["beneficiary_unit_recovery"]["original"][j]=num/1000
    return d

class Captured(BaseException):pass

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--case",choices=["I001","I002","I003"],required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--size",type=int)
    ap.add_argument("--seed",type=int)
    args=ap.parse_args()
    root=Path(__file__).resolve().parent
    i=int(args.case[1:])
    size=7+i-1 if args.size is None else args.size
    seed=289312+i if args.seed is None else args.seed
    if size<1:ap.error("size must be positive")
    if args.out.exists():ap.error("output directory already exists")
    data=json.loads(gzip.decompress((root/"generation_parameters/small_calibration.json.gz").read_bytes()))[args.case]
    d=network(data,random.Random(seed),size)
    args.out.mkdir(parents=True,exist_ok=True)
    (args.out/"instance.json").write_text(json.dumps(d,ensure_ascii=False,indent=1)+"\n",encoding="utf8")
    solver=root/json.loads((root/"solver_code/source_manifest.json").read_text(encoding="utf-8-sig"))["solver"]
    tools=root.parents[2]/"tools"
    sys.path[:0]=[str(solver.parent),str(tools),str(tools/"generators")]
    spec=importlib.util.spec_from_file_location("retained_solver",solver)
    mod=importlib.util.module_from_spec(spec);sys.modules["retained_solver"]=mod;spec.loader.exec_module(mod)
    import gurobipy as gp
    model=[]
    def capture(m,*args,**kwargs):
        assert not args and not kwargs and not m.Params.LazyConstraints
        m.update();model.append(m.copy());raise Captured()
    with patch.object(gp.Model,"optimize",capture):
        try:mod.solve(d)
        except Captured:pass
    m,=model
    m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.TimeLimit=60;m.optimize()
    if not m.SolCount:raise ValueError("no feasible solution")
    sol={"status":"optimal" if m.Status==2 else "feasible","objective":m.ObjVal,"bound":m.ObjBound,
         "maximum_violation":m.MaxVio,"variable_names":[v.VarName for v in m.getVars()],"values":[v.X for v in m.getVars()]}
    (args.out/"solution.json").write_text(json.dumps(sol,indent=1)+"\n",encoding="utf8")
    print(m.NumVars,m.NumConstrs,m.NumQConstrs,m.NumGenConstrs,m.NumSOS)

if __name__=="__main__":
    main()
