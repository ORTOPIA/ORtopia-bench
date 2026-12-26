"""Reproducible controls for the supplemental proof routes.

The rule guard is synthetic and used only to check the application and
dependency audit of a theorem. It is never added to a contestant's model.
"""

from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import proof_limits
from whole import basis, general_kernel as kernel
from . import adapt30, direct30, fixed_transfer, live

_CONTROLS = """
open Lean Meta Elab Term in
elab "statement30% " n:ident : term => do
  inferType (← mkConstWithFreshMVarLevels n.getId)
def liveCopy (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (pin30 p).Raw d × (pin30 p).Raw d
  accepts := fun _ => True
  feasible := fun d y => (pin30 p).feasible d y.1 ∧ y.2 = y.1
  observe := fun d y => (pin30 p).observe d y.2
  value := fun d y => (pin30 p).value d y.1
  sense := (pin30 p).sense
def liveGuard (p : GParam) := { pin30 p with feasible := fun d x => (pin30 p).feasible d x ∧ (statement30% Rule30x0) }
def liveBad (p : GParam) := { pin30 p with feasible := fun d x => (pin30 p).feasible d x ∧ ¬ (statement30% Rule30x0) }
"""


def _controls(pid, rd, interface, rows, names, rule, compiler, work):
    gold = interface[-1][rule]
    adapt30.fixed_transfer._shape(pid, rule, gold)
    text = adapt30.header(pid, rd, interface[0], gold, rows, names)
    text = text.replace("def pin30", live.model_header(interface) + "def pin30")
    # Prefer a genuinely independent bound when the first theorem is
    # already derivable by structural simplification or carries a large
    # existential witness. This choice affects controls only.
    choice={"P0441":2,"P0446":2,"P0496":1}.get(pid,0)
    text += _CONTROLS.replace("Rule30x0","Rule30x"+str(choice))
    controls = ["liveGuard", "liveCopy", "liveBad"]
    for c in controls:
        text += adapt30.comparison(pid, gold, c, "test" + c)
    text += "end\n"
    output = basis.rows.run_lean(compiler, work, ["-s", "65536", "--stdin"], text)
    basis.rows.audit(output, ["test" + c for c in controls])
    used = adapt30.audit_usage(output, "testliveGuard", names)
    states = live.read_states(output)
    return dict(
        passed=bool(used) and states == ["equivalent", "equivalent", "unknown"],
        rule=rule,
        guard_dependencies=used,
        states=states,
        source_sha256=adapt30.sha(text.encode()),
        audit_sha256=adapt30.sha(output.encode()),
    )


def _retargeted(pid, compiler, work, interface):
    # The same public contract replaces several old multi-module formulations.
    if interface[0] != "WholeReference":
        raise ValueError("Unexpected interface")
    cases = {}
    for label, form in [
        ("positive", "True ∧ (WholeReference.model p).feasible d x"),
        ("changed", "False ∧ (WholeReference.model p).feasible d x"),
    ]:
        source = (
            "import WholeReference\nabbrev GParam := WholeReference.Parameter\n"
            "noncomputable def submitted (p : GParam) := { WholeReference.model p with feasible := fun d x => "
            + form
            + " }\n"
        )
        (work / "Submission.lean").write_bytes(source.encode())
        basis.rows.run_lean(compiler, work, ["-o", "Submission.olean", "Submission.lean"])
        proof = direct30.check_ready(pid, work, compiler)
        if not proof:
            raise ValueError("No checked theorem for the control")
        if label == "positive":
            if proof.get("whole") != "equivalent":
                raise ValueError("Positive transfer failed")
        elif proof.get("whole") or not proof.get("specialized"):
            raise ValueError("Incomplete transfer received a verdict or no component was audited")
        cases[label] = proof
    return cases


def _one(pid, rd, lean, cache, meta):
    import judge

    start = time.monotonic()
    rounds = [rd] if rd else direct30.routes()[pid]
    note = dict(problem=pid, rounds=rounds, passed=False)
    try:
        with proof_limits.proof_window(), tempfile.TemporaryDirectory(prefix="r30-check-") as td:
            w = Path(td)
            for src in kernel.CORE:
                name = src.with_suffix(".olean").name
                shutil.copyfile(cache / name, w / name)
            folder = judge.problem_folders()[pid]
            interface = kernel._prepare(pid, folder, lean, w, basis.binding(pid, folder))
            compiler = basis.with_mathlib(lean)
            if not rd:
                note.update(
                    kind="retargeted", cases=_retargeted(pid, compiler, w, interface), passed=True
                )
            else:
                m = adapt30._module(pid, rd)
                rows = adapt30.catalog()[pid][rd]
                src, refs = adapt30.archive_source(pid, rd)
                archive = adapt30._compile_archive(compiler, w, m, src, refs)
                shutil.copyfile(meta / "AdaptRules.olean", w / "AdaptRules.olean")
                rules, digest = adapt30.build_rules(pid, rd, compiler, w)
                tests = [
                    _controls(pid, rd, interface, rows, rules, rule, compiler, w)
                    for rule in interface[-1]
                ]
                note.update(
                    kind="reusable-rule",
                    source_targets=len(rows),
                    sealed=len(rules),
                    archive_sha256=archive,
                    rule_audit_sha256=digest,
                    controls=tests,
                    passed=all(t["passed"] for t in tests),
                )
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        note["issue"] = str(exc)[:660]
    return dict(note, seconds=round(time.monotonic() - start, 2))


def run(pid, lean, jobs):
    if not lean or "version 4.8.0," not in subprocess.check_output(
        [lean, "--version"], text=True, timeout=25
    ):
        raise ValueError("Lean 4.8.0 required")
    if pid and pid not in fixed_transfer.routes():
        raise ValueError("No R20–R28 fixed groups for this problem. Use --verify-routes.")
    items = [*adapt30.plans(), *((p, None) for p in direct30.routes())]
    if pid:
        items = [x for x in items if x[0] == pid]
    with tempfile.TemporaryDirectory(prefix="r30-shared-") as d:
        meta = Path(d)
        cache = kernel._core(lean, meta)
        adapt30.build_meta(basis.with_mathlib(lean), meta)
        results = []
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = [pool.submit(_one, p, r, lean, cache, meta) for p, r in items]
            for future in as_completed(tasks):
                row = future.result()
                print(
                    row["problem"],
                    ",".join(row["rounds"]),
                    "passed" if row["passed"] else "failed",
                    file=sys.stderr,
                    flush=True,
                )
                results.append(row)
    return dict(
        scope="supplementary-proof-controls-only",
        submission_verdict=False,
        tested=sum(len(x["rounds"]) for x in results),
        passed=sum(len(x["rounds"]) for x in results if x["passed"]),
        problems=len(set(p for p, _ in items)),
        independent_runs=len(results),
        results=sorted(results, key=lambda x: (x["problem"], x["rounds"])),
    )
