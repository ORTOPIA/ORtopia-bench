"""Check new Pxxxx.json files in a private local inbox using the public evaluator.

The inbox may contain files directly or one subdirectory per submitter/run.
Only place completed files here (rename a temporary file to Pxxxx.json).
Keep output private. The recovery-aware checker uses its own receipt directory.
No network listener or source-language submissions are enabled.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import time

import evaluate

MAX_BYTES = 128000
# A receipt from the coordinate-only checker must never suppress a fresh proof.
EDITION = "reference-math-3"
MODEL = re.compile(r"P[0-9]{4}\.json")


def _plain(path, *, folder=False):
    try:
        s = path.lstat()
    except OSError:
        return False
    if getattr(s, "st_file_attributes", 0) & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0):
        return False
    return stat.S_ISDIR(s.st_mode) if folder else stat.S_ISREG(s.st_mode)


def _inputs(inbox):
    for p in sorted(inbox.iterdir()):
        if p.name.startswith("."):
            continue
        if _plain(p, folder=True):
            for child in sorted(p.glob("P*.json")):
                if MODEL.fullmatch(child.name) and _plain(child):
                    yield child
        elif MODEL.fullmatch(p.name) and _plain(p):
            yield p


def _stamp(s):
    # Path and open-handle ctime have different meanings on Windows.
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns


def _read(path):
    before = path.lstat()
    if not _plain(path):
        return None
    with path.open("rb") as f:
        if _stamp(os.fstat(f.fileno())) != _stamp(before):
            return None
        data = f.read(MAX_BYTES + 1)
        # An oversized file must never be accepted, even if its prefix parses.
        # Hash the entire file to keep two revisions with the same prefix distinct.
        h = sha256(data)
        if len(data) > MAX_BYTES:
            for block in iter(lambda: f.read(65536), b""):
                h.update(block)
        if _stamp(os.fstat(f.fileno())) != _stamp(before):
            return None
    if _stamp(path.lstat()) != _stamp(before):
        return None
    return h.hexdigest(), data


def _grade(job, interface, lean):
    relative, digest, data, dest = job
    pid = relative.stem
    try:
        receipt = evaluate.evaluate_bytes(pid, data, lean, interface=interface)
    except Exception as exc:
        # An unexpected exception affects just this file, never the next submission.
        from unified import automatic
        receipt = automatic.attach(
            dict(problem=pid, stage="evaluator-error", whole="not-graded",
                 requested_interface=interface, interface=evaluate.selected_interface(pid, interface),
                 submission_sha256=digest, reason=str(exc)[:1600]),
            pid, data,
        )
    if len(data) > MAX_BYTES:
        if receipt["stage"] != "invalid-submission":
            raise ValueError("Byte limit was not enforced")
        receipt["submission_sha256"] = digest
    receipt["inbox_path"] = relative.as_posix()
    receipt["edition"] = EDITION
    verdict = receipt["automatic_check"]["verdict"]
    dest.parent.mkdir(parents=True, exist_ok=True)
    evaluate.write_receipt(dest, receipt)
    return verdict


def run(inbox, output, interface, lean, jobs, interval, once=False):
    inbox, output = inbox.resolve(), output.resolve()
    if inbox.is_relative_to(output) or output.is_relative_to(inbox):
        raise ValueError("Use separate input and private output directories")
    if jobs < 1 or not 0.1 <= interval <= 3600:
        raise ValueError("Specify positive jobs and a poll interval between 0.1 and 3600 seconds")
    ids = set(evaluate.judge.problem_folders())
    if interface == "r20":
        from unified import r20
        ids.intersection_update(r20.supported())
    inbox.mkdir(exist_ok=True, parents=True)
    output.mkdir(exist_ok=True, parents=True)
    pending = {}
    completed = {}
    errors = False
    # Only completed receipts are persisted. Interrupted jobs can run again.
    # Directory names identify runs, never proof routes or grading outcomes.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while True:
            active = {x[0] for x in pending.values()}
            for path in _inputs(inbox):
                rel = path.relative_to(inbox)
                if rel in active:
                    continue
                if rel.stem not in ids:
                    print(f"Unregistered problem for {interface}: {rel}", file=sys.stderr)
                    errors = True
                    continue
                try:
                    stamp = _stamp(path.lstat())
                    if completed.get(rel) == stamp:
                        continue
                    snapshot = _read(path)
                except FileNotFoundError:
                    continue
                if snapshot is None:
                    continue
                digest, data = snapshot
                dest = output / EDITION / interface / rel.parent / rel.stem / (digest + ".json")
                if dest.is_file():
                    completed[rel] = stamp
                    continue
                if len(pending) == jobs:
                    break
                future = pool.submit(_grade, (rel, digest, data, dest), interface, lean)
                pending[future] = rel, stamp
            if pending:
                complete, _ = wait(pending, return_when=FIRST_COMPLETED,
                                   timeout=None if once else interval)
                for future in complete:
                    rel, stamp = pending.pop(future)
                    verdict = future.result()
                    completed[rel] = stamp
                    errors |= verdict == "error"
                    print(json.dumps({"submission": rel.as_posix(), "verdict": verdict}),
                          flush=True)
            elif once:
                return 2 if errors else 0
            else:
                time.sleep(interval)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--inbox", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True, help="Private receipt directory")
    cli.add_argument("--interface", choices=("default", "revised", "r20"), default="default")
    cli.add_argument("--jobs", type=int, default=1)
    cli.add_argument("--poll", type=float, default=2, help="Seconds between checks")
    cli.add_argument("--once", action="store_true", help="Drain the inbox and exit")
    cli.add_argument("--lean", default=os.environ.get("LEAN_BIN") or shutil.which("lean"))
    args = cli.parse_args()
    if not args.lean:
        cli.error("Lean 4.8.0 required. Set LEAN_BIN or pass --lean")
    try:
        return run(args.inbox, args.out, args.interface, args.lean, args.jobs,
                   args.poll, args.once)
    except (OSError, ValueError) as exc:
        cli.error(str(exc))
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    sys.exit(main())
