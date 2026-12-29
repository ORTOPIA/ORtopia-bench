"""Solve one or all registered benchmark instances on the original continuous-time process."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
from package_io import (DATA, SOURCE, add_selection, check, ensure_output, environment, folder,
                        read, regenerate, select, sha, verify_one)


@contextmanager
def file_lock(path):
    if os.name=="nt":
        from run_original import lock
        with lock(path):
            yield
    else:
        import fcntl
        with path.open("a+b") as stream:
            fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
            try:
                yield
            finally:
                fcntl.flock(stream,fcntl.LOCK_UN)


def solve(item, output, inputs):
    from run_explicit import case_run
    row,entry,certified = item
    case_id=row["source_id"]
    dest=folder(output,row)
    work=output / ".in_progress"
    work.mkdir(parents=True,exist_ok=True)
    with file_lock(work / (case_id + ".lock")):
        if dest.is_dir():
            verify_one(dest,row,entry,certified,archived=False)
            print(row["id"],"already solved and verified",flush=True)
            return
        case=work / "cases" / case_id
        case.mkdir(parents=True,exist_ok=True)
        if inputs is None:
            regenerate(row,entry,case/"instance.json")
        else:
            provided=folder(inputs,row)/"instance.json"
            check(sha(provided)==entry["sha256"],f"{row['id']} input differs from registered case")
            shutil.copyfile(provided,case/"instance.json")
        ledger=case/"runtime.json"
        if not ledger.exists():
            # The frozen training and policy search have already used this much time.
            with ledger.open("x",encoding="utf8") as stream:
                json.dump(dict(attempts=[],prior_s=certified["cumulative_solve_seconds"]),stream)
        case_run(work,SOURCE,case_id)
        verify_one(case,row,entry,certified,archived=False)
        (case/"solve.lock").unlink(missing_ok=True)
        dest.parent.mkdir(parents=True,exist_ok=True)
        case.rename(dest)
        print(row["id"],"solved and independently verified",flush=True)


def public_policy(item, output, inputs):
    """Use public arrival parameters and a disjoint training and selection panel."""
    from source_model import solver as engine
    row, entry, _ = item
    dest = folder(output, row)
    dest.mkdir(parents=True, exist_ok=True)
    source = dest / "instance.json"
    if inputs is None:
        regenerate(row, entry, source)
    else:
        source = folder(inputs, row) / "instance.json"
    check(sha(source) == entry["sha256"], "Wrong public instance")
    d = read(source)
    train = engine.seed_sequence(d, "training", 10)
    selection = engine.seed_sequence(d, "selection", 24)
    (staff, order), _ = engine.select_policy(
        engine.prepare(d), d, train, selection, float("inf"))
    proposal = {"case_id": d["id"], "policy": {
        "staffing": list(map(float, staff)), "priority": [int(j)+1 for j in order],
        "rule": "greedy_priority"}}
    with (dest / "solution.json").open("x", encoding="utf8") as stream:
        json.dump(proposal, stream, allow_nan=False)
    print(row["id"], dest / "solution.json", flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    add_selection(parser)
    parser.add_argument("--out",required=True,type=Path,help="separate output directory for solutions and certificates")
    parser.add_argument("--instances",type=Path,help="input directory produced by generator.py")
    parser.add_argument("--jobs",type=int,choices=(1,2,3),default=3)
    args=parser.parse_args()
    items = select(parser, args)
    output = ensure_output(args.out)
    if not (SOURCE / "cases").is_dir():
        # Historical baseline certificates are optional for the public search.
        for item in items:
            public_policy(item, output, args.instances)
        return
    environment()
    if os.name!="nt":
        # The certified solver uses a Windows file lock in its original supervisor.
        # Its computation runs unchanged; only the supervisor lock is OS-specific.
        import run_original
        run_original.lock=file_lock
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures=[executor.submit(solve,item,output,args.instances) for item in items]
        for result in futures:
            result.result()


if __name__=="__main__":
    main()

