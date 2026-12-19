"""Recompute the paper's full-class regret bounds for a registered original market."""
import argparse
from pathlib import Path
import time

from solver import ROOT, digest, read, write
from original_solver import solve

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--instance-file", required=True, type=Path)
    cli.add_argument("--output", required=True, type=Path)
    args = cli.parse_args()
    if args.output.resolve() == args.instance_file.resolve():
        cli.error("Use a distinct output file")
    start = time.perf_counter()
    answer = solve(read(args.instance_file))
    answer.update(instance_sha256=digest(args.instance_file), model_sha256=digest(ROOT / "mathematical_model.tex"),
                  runtime_seconds=time.perf_counter() - start)
    write(args.output, answer)
    print(answer["status"], answer.get("lower_bound"), answer.get("upper_bound"))
