"""Compute an optimal original MP policy and its independent exact Bellman certificate."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

METHODS = Path(__file__).resolve().parent / "methods"
sys.path.insert(0,str(METHODS))
from policy import public_result
from proof import verify


def solve(instance, output, time_limit=3600, gurobi=False):
    instance, output=Path(instance).resolve(), Path(output).resolve()
    data=json.loads(instance.read_bytes())
    case=data["instance_id"]
    if case not in {f"{t}_{i:02d}" for t,n in (("small",3),("medium",4),("large",3)) for i in range(1,n+1)}:
        raise ValueError("Unknown registered instance")
    output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=output) as temp:
        local=Path(temp)/f"{case}.json"
        subprocess.run([sys.executable,"-B",str(METHODS/"full_mp.py"),"--instance",str(instance),
                        "--output",str(local),"--time-limit",str(time_limit)],check=True)
        if not verify(instance,local)["passed"]:
            raise ValueError("Independent optimum verification failed")
        raw=json.loads(local.read_bytes())
        result=public_result(data,raw)
        if gurobi and data["size"]!="small":
            from bellman_lp import solve as bellman
            details=bellman(instance,time_limit,local)
            if not details["passed"]:
                raise ValueError("Gurobi Bellman LP did not verify the optimum")
            payload=json.dumps(details,indent=2,allow_nan=False)+"\n"
            (output/"gurobi_crosscheck.json").write_text(payload,encoding="utf-8")
        shutil.copyfile(local,output/"scaled_solution.json")
        shutil.copyfile(local.with_suffix(".potentials.npz"),output/raw["certificate"]["file"])
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance-file","--instance",dest="instance",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--time-limit",type=float,default=3600)
    parser.add_argument("--gurobi",action="store_true",help="also solve the exact Bellman LP for medium/large cases")
    a=parser.parse_args()
    if a.output.resolve()==a.instance.resolve() or a.output.name in ("scaled_solution.json","gurobi_crosscheck.json"):
        parser.error("Choose a distinct solution output name")
    result=solve(a.instance,a.output.parent,a.time_limit,a.gurobi)
    a.output.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    print(a.output)
