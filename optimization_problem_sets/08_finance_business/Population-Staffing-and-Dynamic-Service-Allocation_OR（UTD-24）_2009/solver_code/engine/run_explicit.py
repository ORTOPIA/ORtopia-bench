"""Build IV-04 policy matrices, solve within cumulative budgets, and evaluate on original event paths."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
DEFAULT_NATIVE = Path("C:/Users/lenovo/paper_pipeline_runs/20261130_III_IV_relay/native20")
CASE_IDS = [f"{tier}_{index:02}" for tier,count in (("small",3),("medium",4),("large",3)) for index in range(1,count+1)]
OUTPUTS = ("instance.json","solution.json","policy.npz","policy_meta.json","dispatch_matrix.npz")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write(path,data):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(data,ensure_ascii=False,allow_nan=False,indent=2),encoding="utf-8")
    temp.replace(path)


def load_policy(folder):
    import numpy as np
    out = read(folder/"policy_meta.json")
    with np.load(folder/"policy.npz",allow_pickle=False) as arrays:
        out.update({k:arrays[k] for k in arrays.files})
    return out


def save_policy(folder,table):
    import numpy as np
    arrays = {k:v for k,v in table.items() if isinstance(v,np.ndarray)}
    meta = {k:v for k,v in table.items() if k not in arrays}
    with (folder/"policy.tmp").open("wb") as fp:
        np.savez_compressed(fp,**arrays)
    (folder/"policy.tmp").replace(folder/"policy.npz")
    write(folder/"policy_meta.json",meta)


def imports_from(source):
    os.environ["IV04_SOURCE_DIR"] = str(source)
    if str(source) not in sys.path:
        sys.path.append(str(source))


def worker(folder,source):
    from proposal import find_policy
    from policy_matrix import write_matrix
    from table_events import compare
    inp = read(folder/"instance.json")
    prior_folder = source/"cases"/folder.name
    prior = read(prior_folder/"solution.json")["policy"]
    order,staff = prior["priority"],prior["staffing"]
    selected,tuning,seeds = find_policy(inp,staff,order,"explicit-improve-v2")
    save_policy(folder,selected)
    write_matrix(folder,inp,selected)
    comparison = compare(inp,selected,order,staff,order,paths=384,stage="explicit-heldout-v2")
    bounds = read(prior_folder/"source_verification.json")["deterministic_bounds"]
    write(folder/"solution.json",dict(case_id=folder.name,selected_variant=selected["variant"],
              staffing=selected["staffing"].tolist(),residual_priority=order,
              heldout=comparison,selection_seeds=seeds["table_select"],tuning=tuning,
              search_seeds=seeds["staff_screen"]+seeds["table_screen"],reserve_fraction=selected["reserve_fraction"],
              source_bounds={key:val for key,val in bounds.items() if key.startswith("optimal_population_cost_")},
              claim="Feasible nonanticipating policy for the original population process; estimated expected cost.",
              global_optimality_proved=False))


def case_run(root,source,name):
    from run_original import lock
    from audit_events import audit
    from policy_matrix import verify_matrix
    folder = root/"cases"/name
    former = source/"cases"/name
    budget = folder/"runtime.json"
    with lock(folder/"solve.lock"):
        previous = read(former/"original_solve_budget.json")
        if "active" in previous:
            raise RuntimeError(f"{name} has an active original solve")
        state = read(budget) if budget.is_file() else {"attempts":[]}
        state["cap_s"] = 3600
        state["prior_s"] = max(previous["cumulative_seconds"],state.get("prior_s",0))
        if "active" in state:
            interrupted = state.pop("active")
            state["attempts"].append(dict(seconds=min(interrupted["allowance"],max(0,time.time()-interrupted["start"])),interrupted=True))
        def account():
            state["new_cumulative_s"] = sum(x["seconds"] for x in state["attempts"])
            state["total_s"] = state["prior_s"] + state["new_cumulative_s"]
        account()
        if state["total_s"]>3600:
            raise RuntimeError("Historical solve budget exceeds cap")
        binding = {f:digest(HERE/f) for f in ("policy_fit.py","policy_matrix.py","table_events.py","run_explicit.py","proposal.py")}
        binding.update({"input":digest(folder/"instance.json"),"prior_policy":digest(former/"solution.json"),
                        "prior_verification":digest(former/"source_verification.json"),"source_engine":digest(source/"solver.py")})
        cached = state.get("binding")==binding and set(state.get("files",{}))==set(OUTPUTS)
        if cached:
            cached = all((folder/k).is_file() and digest(folder/k)==v for k,v in state["files"].items())
        if not cached:
            limit = math.floor(3600-state["total_s"]-2)
            if limit<=0:
                raise RuntimeError(f"{name} reached cumulative solve budget")
            state.pop("files",None)
            state.update(binding=binding,active=dict(allowance=limit,start=time.time()))
            write(budget,state)
            start = time.monotonic()
            success = False
            try:
                subprocess.run([sys.executable,"-B","-X","utf8",str(HERE/"run_explicit.py"),"--worker",str(folder),"--source",str(source)],
                               check=True,timeout=limit,env={**os.environ,"OPENBLAS_NUM_THREADS":"1","OMP_NUM_THREADS":"1","MKL_NUM_THREADS":"1"})
                success = True
            finally:
                elapsed = time.monotonic()-start
                state.pop("active")
                state["attempts"].append(dict(seconds=elapsed,success=success))
                account()
                if success:
                    state["files"] = {f:digest(folder/f) for f in OUTPUTS}
                write(budget,state)
            if state["total_s"]>3600:
                raise RuntimeError(f"{name} exceeded cumulative solve budget")
        table = load_policy(folder)
        inp,sol = read(folder/"instance.json"),read(folder/"solution.json")
        cert = verify_matrix(folder,inp,table)
        event = audit(inp,table,sol["residual_priority"],sol,read(former/"solution.json"))
        write(folder/"audit.json",dict(matrix=cert,event=event,bindings=state["files"],
               verifier_sha256=digest(HERE/"audit_events.py"),matrix_verifier_sha256=digest(HERE/"policy_matrix.py")))
        write(budget,state)
        print(name,cert["variables"],cert["constraints"],cert["nonredundant_constraints"],round(state["total_s"],2),flush=True)


def run(root,source,native,jobs):
    from run_original import lock
    from generator import generate_all
    root.mkdir(parents=True,exist_ok=True)
    with lock(root/"explicit.lock"):
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            fresh = Path(tmp)
            manifest = generate_all(native,fresh)
            if [x["id"] for x in manifest["instances"]] != CASE_IDS:
                raise RuntimeError("Source case manifest mismatch")
            for entry in manifest["instances"]:
                path = Path(entry["file"])
                if digest(fresh/path)!=entry["sha256"] or digest(source/path)!=entry["sha256"]:
                    raise RuntimeError("Regenerated source input differs from reviewed source")
                (root/path).parent.mkdir(parents=True,exist_ok=True)
                if not (root/path).is_file() or digest(root/path)!=entry["sha256"]:
                    shutil.copyfile(fresh/path,root/path)
            shutil.copyfile(fresh/"instances_manifest.json",root/"instances_manifest.json")
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = {key:pool.submit(case_run,root,source,key) for key in CASE_IDS}
            failures = []
            for name,future in results.items():
                try:
                    future.result()
                except Exception as err:
                    print(f"{name}: {type(err).__name__}: {err}",file=sys.stderr,flush=True)
                    failures.append(name)
        if failures:
            raise RuntimeError(f"Cases requiring repair: {failures}")
        from summarize_explicit import summarize
        summarize(root,source)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-root",type=Path,default=DEFAULT_NATIVE)
    parser.add_argument("--source",type=Path)
    parser.add_argument("--out",type=Path,default=HERE)
    parser.add_argument("--jobs",type=int,default=3,choices=(1,2,3))
    parser.add_argument("--worker",type=Path)
    args = parser.parse_args()
    src = (args.source or args.native_root/"scale_20261202/IV-04/original_population").resolve()
    imports_from(src)
    if args.worker is not None:
        worker(args.worker,src)
    else:
        run(args.out.resolve(),src,args.native_root.resolve(),args.jobs)

