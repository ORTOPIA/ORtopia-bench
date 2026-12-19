"""Regenerate IV-04 original-model inputs, run budgeted solves and audit each policy."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha256
from contextlib import contextmanager
import argparse
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from generator import generate_all

HERE=Path(__file__).resolve().parent
CASES=[f"{tier}_{i:02}" for tier,n in (("small",3),("medium",4),("large",3)) for i in range(1,n+1)]
LIMIT=3600
DEFAULT_NATIVE=Path(r"C:\Users\lenovo\paper_pipeline_runs\20261130_III_IV_relay\native20")


def read(path):
    return json.loads(path.read_bytes())


def write(path,obj):
    stage=path.with_suffix(".tmp")
    with stage.open("w",encoding="utf8") as stream:
        json.dump(obj,stream,ensure_ascii=False,allow_nan=False,indent=2)
    stage.replace(path)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


@contextmanager
def lock(path):
    import msvcrt
    with path.open("a+b") as f:
        if not f.tell():
            f.write(b"0");f.flush()
        f.seek(0);msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
        try:yield
        finally:
            f.seek(0);msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)


def worker(case,sec):
    import solver
    from continuous_bound import bound
    raw=read(case/"instance.json")
    sol=solver.solve(raw,seconds=min(90,sec*.85))
    write(case/"solution.json",sol)
    write(case/"continuous_lower.json",bound(raw))


def solve_one(root,native,case_id):
    p=root/"cases"/case_id
    ledger=p/"original_solve_budget.json"
    with lock(p/"original_solve.lock"):
        prior=read(native/"scale_20261202"/"IV-04"/"time_ledger"/(case_id+".json"))
        if "active" in prior:
            raise RuntimeError(f"{case_id} prior solve still active")
        reserved=8.0 if case_id=="small_01" else 0.0
        state=read(ledger) if ledger.exists() else {"old_edition_seconds":prior["consumed_seconds"],"setup_trials_reserved_seconds":reserved,"attempts":[]}
        state["old_edition_seconds"]=max(state["old_edition_seconds"],prior["consumed_seconds"])
        if "active" in state:
            old=state.pop("active")
            used=min(old["allowance"],max(0,time.time()-old["start"]))
            state["attempts"].append({"seconds":used,"interrupted":True})
        consumed=state["old_edition_seconds"]+state["setup_trials_reserved_seconds"]+sum(a["seconds"] for a in state["attempts"])
        binding={k:digest(f) for k,f in {"solver":HERE/"solver.py","bound":HERE/"continuous_bound.py","input":p/"instance.json"}.items()}
        if state.get("binding")==binding and state.get("files") and all((p/k).is_file() and digest(p/k)==h for k,h in state["files"].items()):
            write(ledger,state)
            return
        secs=min(240,math.floor(LIMIT-consumed))
        if secs<=4:
            raise RuntimeError(f"{case_id} cumulative allowance exhausted")
        state.pop("files",None);state.update(binding=binding,active=dict(start=time.time(),allowance=secs))
        write(ledger,state);start=time.perf_counter();success=False
        try:
            subprocess.run([sys.executable,"-B","-X","utf8",str(Path(__file__).resolve()),"--worker",str(p),"--seconds",str(secs)],
                           check=True,timeout=secs,cwd=HERE,
                           env={**os.environ,"OPENBLAS_NUM_THREADS":"1","OMP_NUM_THREADS":"1","MKL_NUM_THREADS":"1"})
            success=True
        finally:
            elapsed=time.perf_counter()-start
            state.pop("active");state["attempts"].append(dict(seconds=min(elapsed,secs),wall_seconds=elapsed,success=success))
            state["cumulative_seconds"]=consumed+min(elapsed,secs)
            if success: state["files"]={k:digest(p/k) for k in ("solution.json","continuous_lower.json")}
            write(ledger,state)
        print(case_id,"solved",round(elapsed,2),flush=True)


def run(root,native,jobs=3,verify_results=True):
    root.mkdir(parents=True,exist_ok=True)
    with lock(root/"original_population.lock"):
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            stage=Path(tmp)
            manifest=generate_all(native,stage,20261202)
            if {r["id"] for r in manifest["instances"]}!=set(CASES):
                raise RuntimeError("Case set mismatch")
            import shutil
            for name in ["instances_manifest.json"]+[r["file"] for r in manifest["instances"]]:
                f=root/name;f.parent.mkdir(parents=True,exist_ok=True)
                if f.exists() and digest(f)!=digest(stage/name) and name!='instances_manifest.json':
                    raise RuntimeError("Instance replay mismatch "+name)
                if not f.exists() or digest(f)!=digest(stage/name):
                    shutil.copyfile(stage/name,f)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda k:solve_one(root,native,k),CASES))
        if verify_results:
            from summarize import summarize
            summarize(root)


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--root",type=Path,default=HERE)
    cli.add_argument("--native-root",type=Path,default=DEFAULT_NATIVE)
    cli.add_argument("--jobs",type=int,default=3)
    cli.add_argument("--solve-only",action="store_true")
    cli.add_argument("--worker",type=Path)
    cli.add_argument("--seconds",type=int,default=90)
    args=cli.parse_args()
    if args.worker:worker(args.worker,args.seconds)
    else:run(args.root,args.native_root,args.jobs,not args.solve_only)

