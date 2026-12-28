"""CLI support for this paper's registered generator, solver and reference checker."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZipFile
import argparse
import json
import math
import os

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data_instances"
def read(path):
    return json.loads(path.read_bytes())

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def json_hash(obj):
    packed = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    return sha256(packed.encode()).hexdigest()

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        f.write(data.encode("utf-8"))
    try:
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)

def seed_input(row):
    with ZipFile(ROOT/"instance_generator"/"seed_inputs.zip") as archive:
        inp = json.loads(archive.read(row["id"] + ".json"))
    require(json_hash(inp)==row["source_sha256"], "Generator source input fingerprint differs")
    return inp

def generate(row):
    from algorithm import make_instance
    obj=make_instance(seed_input(row),row["source_id"],row["seed"],row.get("minimum"))
    require(obj["id"]==row["source_id"], "Generator identity mismatch")
    if row.get("scope"):
        require(obj.get("scope")==row["scope"], "Wrong continuous domain")
    else:
        require(obj["target"]==row["minimum"],"Generator target mismatch")
    require((obj["variables"],obj["constraints"])==(row["variables"],row["constraints"]),"Generated dimensions differ")
    return obj

def check(instance, sol):
    from verify import verify
    verdict=verify(deepcopy(instance),deepcopy(sol),[])
    require(verdict.get("passed") is True and not verdict.get("issues"),"Paper-specific check failed: "+repr(verdict))
    require(math.isfinite(sol["value"]) and math.isclose(verdict["value"],sol["value"],rel_tol=1e-9,abs_tol=1e-9),
            "Recomputed objective differs")
    require(verdict["variables"]==instance["variables"] and verdict["constraints"]==instance["constraints"],
            "Recomputed dimensions differ")
    return verdict

def case_paths(manifest, args):
    require(sha(ROOT/"mathematical_model.tex")==manifest["model_sha256"],"Model fingerprint differs")
    for filename,h in manifest["code_sha256"].items():
        require(sha(ROOT/filename)==h,f"Source code fingerprint differs: {filename}")
    selected=[r for r in manifest["instances"] if args.all or r["id"]==args.case]
    require(selected, "Unknown public case number")
    return selected

def out_root(path):
    dest=path.resolve()
    require(dest!=ROOT and not any(dest.is_relative_to(ROOT/folder) for folder in
                                   ("data_instances","solver_code","instance_generator")), "Choose a separate output directory")
    return dest

def main(mode):
    parser=argparse.ArgumentParser(description={"generate":"Regenerate registered input data",
              "solve":"Solve registered inputs", "check":"Recheck reference solutions and objectives"}[mode])
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", metavar="I001")
    group.add_argument("--all", action="store_true")
    if mode in ("generate","solve"):
        parser.add_argument("--out",required=True,type=Path,help="Destination for tier/Ixxx JSON files")
    if mode in ("solve","check"):
        parser.add_argument("--inputs",type=Path,default=DATA,help="Directory containing tier/Ixxx/instance.json")
    if mode=="check":
        parser.add_argument("--results",type=Path,default=DATA,help="Directory containing tier/Ixxx/solution.json")
    args=parser.parse_args()
    if hasattr(args,"out"):
        args.out=out_root(args.out)
    manifest=read(DATA/"instances_manifest.json")
    for row in case_paths(manifest,args):
        rel=Path(row["tier"])/row["id"]
        if mode=="generate":
            inst=generate(row)
            target=args.out/rel/"instance.json"
            write(target,inst)
            require(sha(target)==row["files"]["instance.json"],"Regenerated input fingerprint differs")
        else:
            path=args.inputs/rel/"instance.json"
            require(sha(path)==row["files"]["instance.json"],"Input fingerprint differs")
            inst=read(path)
            if mode=="solve":
                from algorithm import advance
                answer=advance(inst,[])
                require(answer["operation"]=="finish","Incomplete solution")
                sol=answer["result"]
                check(inst,sol)
                write(args.out/rel/"solution.json",sol)
            else:
                stored=args.results/rel/"solution.json"
                if args.results.resolve()==DATA:
                    for filename,h in row["files"].items():
                        require(sha(DATA/rel/filename)==h,f"Archive changed: {rel}/{filename}")
                sol=read(stored)
                verdict=check(inst,sol)
                if args.results.resolve()==DATA:
                    archived=read(DATA/rel/"verification.json")
                    require(archived["verdict"]==verdict and archived["changed_value_detected"],"Archived verdict mismatch")
                if "population_reference.json" in row["files"]:
                    from appointment_population import evaluate
                    source=seed_input(row)["parameters"]
                    stored_cost=read(DATA/rel/"population_reference.json")
                    if args.results.resolve()==DATA or sha(stored)==row["files"]["solution.json"]:
                        require(evaluate(source,sol["witness"]["appointments"])==stored_cost["evaluation"],
                                "Original law evaluation differs")
                if "continuous_reference.json" in row["files"]:
                    cont=read(DATA/rel/"continuous_reference.json")
                    require(sha(ROOT/"solver_code"/"uniform_marginals_proof.md")==cont["proof_sha256"],
                            "Continuous proof fingerprint differs")
        print(f"{mode} {row['id']} ({row['source_id']})")
