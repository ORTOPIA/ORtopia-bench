"""Reproducible positive and negative contract controls, isolated from evaluation."""

from __future__ import annotations

import shutil, subprocess, tempfile, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import sys
import proof_limits
from whole import basis, general_kernel as kernel, general_terms, replay_interfaces
from . import live


def controls(pid, folder, interface, mathlib):
    module, *_, rules = interface
    direction = replay_interfaces.opposite_direction(pid, folder)
    doc = replay_interfaces.control(direction)
    negative = general_terms.compile_model(doc, general_terms.contract(pid, folder))
    src = (
        "import "
        + module
        + "\n"
        + live.imports(module, mathlib)
        + kernel.OPTIONS
        + live.model_header(interface)
        + kernel._model(negative)
    )
    targets = []
    for i, (rule, ref) in enumerate(rules.items()):
        # A distinct private score coordinate, in alternating product order.
        # Do not assert the desired result in the tactics. Only audit the
        # returned proof after the same comparison used by live submissions.
        aux_first = int(pid[1:]) % 2 == 0
        raw = "(GValue p) × ((m p).Raw d)" if aux_first else "((m p).Raw d) × (GValue p)"
        x, v = ("x.2", "x.1") if aux_first else ("x.1", "x.2")
        tag = "Wrap" + str(i)
        src += f"""
namespace {tag}
def m (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {ref}
def recoded (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => {raw}
  accepts := fun _ => False
  feasible := fun d x => {v} = (m p).value d {x} ∧ (m p).feasible d {x}
  observe := fun d x => (m p).observe d {x}
  value := fun d x => {v}
  sense := (m p).sense
end {tag}
"""
        src += live.branch(pid, module, rule, ref, tag + ".recoded", "Plus" + str(i))
        src += live.branch(pid, module, rule, ref, "submitted", "Minus" + str(i))
        targets.extend(["comparePlus" + str(i), "compareMinus" + str(i)])
    return src + "end\n", targets


def check_prepared(pid, folder, work, interface, lean):
    mathlib = any("import Mathlib" in p.read_text(encoding="utf8") for p in work.glob("*.lean"))
    compiler = basis.with_mathlib(lean) if mathlib else lean
    text, names = controls(pid, folder, interface, mathlib)
    proof_limits.mark_phase("generalization-controls")
    out = basis.rows.run_lean(compiler, work, ["--stdin"], text)
    basis.rows.audit(out, names)
    states = live.read_states(out)
    if len(states) != len(names):
        raise ValueError("Missing or ambiguous result")
    return dict(
        problem=pid,
        stage="lean",
        passed=states == ["equivalent", "different"] * len(interface[-1]),
        interface=interface[0],
        rules=list(interface[-1]),
        theorems=names,
        states=states,
        source_sha256=live.digest(text.encode()),
        log_sha256=live.digest(out.encode()),
    )


def check_strategies(pid, work, interface, lean):
    """Exercise recovered tactics on a fresh, semantically neutral constraint.

    Run separately from the common comparison and the direct fragments so that
    neither can claim success for a strategy it bypassed. The temporary work
    directory belongs to this invocation of verify() alone.
    """
    from . import fixed_transfer

    if pid not in fixed_transfer.routes():
        return {}
    module, param, *_, rules = interface
    compiler = basis.with_mathlib(lean)
    reports = {}
    for rule, gold in rules.items():
        proof_limits.mark_phase("strategy-control")
        source = (
            f"import {module}\nabbrev GParam := {param}\n"
            "noncomputable def submitted (p : GParam) := { "
            + gold
            + " with feasible := fun d x => True ∧ ("
            + gold
            + ").feasible d x }\n"
        )
        (work / "Submission.lean").write_text(source, encoding="utf8")
        basis.rows.run_lean(compiler, work, ["-o", "Submission.olean", "Submission.lean"])
        proof = fixed_transfer._certificate(
            pid,
            work,
            compiler,
            fixed_transfer._search(pid, rule, gold),
            "strategy",
            "neutral-constraint-control",
            rule,
        )
        reports[rule] = proof
    return reports


def verify(pid, lean, cache):
    import judge

    start = time.monotonic()
    try:
        with proof_limits.proof_window(), tempfile.TemporaryDirectory(
            prefix="ortopia-interface-"
        ) as tmp:
            work = Path(tmp)
            folder = judge.problem_folders()[pid]
            for src in kernel.CORE:
                name = src.with_suffix(".olean").name
                shutil.copyfile(cache / name, work / name)
            interface = kernel._prepare(pid, folder, lean, work, basis.binding(pid, folder))
            result = check_prepared(pid, folder, work, interface, lean)
            strategy = check_strategies(pid, work, interface, lean)
            if strategy:
                result["strategies"] = strategy
                result["passed"] = result["passed"] and all(
                    r["graph_status"] == "equivalent" for r in strategy.values()
                )
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as err:
        result = dict(problem=pid, stage="control-error", passed=False, reason=str(err)[:640])
    return dict(result, seconds=round(time.monotonic() - start, 2))


def run(pid, lean, jobs):
    import judge

    ids = [pid] if pid else sorted(judge.problem_folders())
    if not lean or "version 4.8.0," not in subprocess.check_output(
        [lean, "--version"], text=True, timeout=20
    ):
        raise ValueError("Lean 4.8.0 required")
    with tempfile.TemporaryDirectory(prefix="ortopia-shared-") as shared:
        core = kernel._core(lean, Path(shared))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = [pool.submit(verify, k, lean, core) for k in ids]
            results = []
            for task in as_completed(tasks):
                r = task.result()
                print(
                    r["problem"], "passed" if r["passed"] else "failed", file=sys.stderr, flush=True
                )
                results.append(r)
    return {
        "scope": "contract-controls-only",
        "submission_verdict": False,
        "tested": len(results),
        "strategy_problems": sum(bool(r.get("strategies")) for r in results),
        "strategy_rules": sum(len(r.get("strategies", {})) for r in results),
        "passed": sum(r["passed"] for r in results),
        "results": sorted(results, key=lambda r: r["problem"]),
    }
