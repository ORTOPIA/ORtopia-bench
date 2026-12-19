"""Generate and solve a published P0201 small case.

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

def grid(d,rng,n):
    import itertools
    bus=d["sets"]["buses"]; lines=d["sets"]["lines"]
    src=d["topology"]["from_bus"]; dest=d["topology"]["to_bus"]
    present={tuple(sorted(pair)) for pair in zip(src,dest)}
    options=[(a,b) for a,b in itertools.combinations(bus,2) if tuple(sorted([a,b])) not in present]
    rng.shuffle(options)
    original=len(lines)
    for i,(a,b) in enumerate(options[:n]):
        j=rng.randrange(original)
        lines.append(f"l{len(lines)+1}");src.append(a);dest.append(b)
        factor=rng.uniform(.90,1.1)
        for k,x in d["line"].items():
            x.append(1 if k=="availability" else round(x[j]*factor,6))
        d["derived"]["M"].append(round(d["line"]["susceptance"][-1]*(d["angle"]["upper"]-d["angle"]["lower"]),6))
    d["metadata"]={"instance_id":f"small_lines_{len(lines)}","size":"small",
                   "generator":"line-expansion","scale":3*len(lines)+2*len(bus)+len(d["sets"]["generators"])}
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
    size=9+i-1 if args.size is None else args.size
    seed=291613+i if args.seed is None else args.seed
    if size<1:ap.error("size must be positive")
    if args.out.exists():ap.error("output directory already exists")
    data=json.loads(gzip.decompress((root/"generation_parameters/small_calibration.json.gz").read_bytes()))[args.case]
    d=grid(data,random.Random(seed),size)
    d["metadata"]["seed"]=seed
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
