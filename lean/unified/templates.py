"""Re-elaborate proof modules after replacing their model imports with current ones.

A tactic succeeding only on an old objective, an alternative reference or a
premise cannot inhabit the final type.  No candidate sources ship in this index.
"""

from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import json, re, os, shutil, subprocess, tempfile
import proof_limits
from whole import basis

HERE = Path(__file__).resolve().parent
PIN = "620667d3ef1e6bde00ed7b279d4d757f1d7b3df33eb20a5dae6897d9c133603c"


def digest(b):
    return sha256(b).hexdigest()


@lru_cache(maxsize=1)
def index():
    data = (HERE / "proof_index.json").read_bytes()
    if digest(data) != PIN:
        raise ValueError("Proof library index changed")
    return json.loads(data)


def source(oid):
    b = (HERE / "routes" / (oid + ".lean")).read_bytes()
    if digest(b) != oid:
        raise ValueError("Modified theorem module")
    return b


def binding(modules, names, kind="Submission"):
    if kind not in ("Submission", "Predicates"):
        raise ValueError("Invalid model source")
    imports = "".join("import " + n + "\n" for n in ["PlanGraph", "Pilot", kind, *modules])
    # Use a fresh module and a fully spelled-out goal. The name of an old
    # theorem, a #check in a proof file or a status line cannot assign credit.
    goal = "∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)"
    code = (
        imports
        + """
set_option autoImplicit false
set_option maxRecDepth 12000
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
def ortopiaBound : Pilot.Finding ("""
        + goal
        + """) := by
  first
"""
    )
    for n in names:
        code += f"  | exact .equivalent {n}\n  | exact .different {n}\n"
    return (
        code
        + """  | exact .unknown
#print axioms ortopiaBound
#reduce ortopiaBound.status
"""
    )


def _try(route, work, compiler, seen, *, transfer=None):
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    with tempfile.TemporaryDirectory(prefix="ortopia-proof-") as tmp:
        root = Path(tmp)
        for p in work.glob("*.olean"):
            # A replay can rebuild GraphArithmetic0. Never replace the active
            # model's hard-linked module with an unrelated proof dependency.
            if p.stem in route["modules"]:
                continue
            try:
                os.link(p, root / p.name)
            except OSError:
                shutil.copyfile(p, root / p.name)
        mods = []
        candidates = []
        exports = set()
        # An exported theorem may be namespaced. Include only identifiers
        # occurring in the trusted modules. Lean checks both polarities.
        for module, oid in route["modules"].items():
            src = source(oid)
            if module not in [
                "Proof",
                "Seal",
                "auditCheck",
                "enhance1Check",
                "Upgrade",
                "Bridge",
                "Repair",
                "Step1",
                "Step2",
                "Step3",
                "Boundary",
                "Check17",
                "Check16",
                "Preserve",
                "Faithful",
                "Original",
                "JointDef",
                "Joint",
                "Flow",
                "Calc",
                "SplitMeasure",
                "Law",
                "HLayer",
                "Physical",
                "GraphArithmetic0",
            ]:
                raise ValueError("Untrusted module name")
            path = root / (module + ".lean")
            path.write_bytes(src)
            key = tuple(route["modules"][k] for k in [*mods, module])
            if key in seen:
                return None
            try:
                log = basis.rows.run_lean(
                    compiler,
                    root,
                    ["-Dlinter.unusedVariables=false", "-o", module + ".olean", path.name],
                )
            except ValueError:
                seen.add(key)
                raise
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise ValueError("Unaudited proof")
            mods.append(module)
            targets = re.findall(
                r"(?m)^'([a-zA-Z0-9_'.]+)' (?:depends on axioms:|does not depend on any axioms)",
                log,
            )
            if transfer:
                exports.update(targets)
                if len(mods) < len(route["modules"]):
                    continue
                from . import gap31

                checked = gap31.check(transfer, mods, exports, compiler, root, models=work)
                if checked:
                    checked.update(
                        status=checked.get("status", "unknown" if checked["business_status"] == "equivalent" else "different"),
                        modules=dict(route["modules"]), rounds=route["origins"],
                        compiled_submission_sha256=digest((work / "Submission.lean").read_bytes()),
                        reference_sha256=digest((work / checked.get("reference", "WholeReference.lean")).read_bytes()),
                    )
                    from . import strict34
                    strict = strict34.check_ready(transfer, root, compiler, checked)
                    if strict:
                        checked["identity_graph"] = strict
                return checked
            # A proof with a changed business interpretation may still be
            # valuable, but must never replace a theorem about the live models.
            for n in targets:
                if n.split(".")[-1] in (
                    "R13exact",
                    "wholeVerified",
                    "fullClaim",
                    "effective",
                    "checkedClaim",
                    "Counter",
                    "result",
                    "checked",
                    "separation",
                    "different",
                    "claim",
                    "R14claim",
                    "R14result",
                    "R14",
                    "R14separation",
                    "equivalent",
                    "exactGraph",
                ):
                    candidates.append(n)
            if (
                module
                in (
                    "Proof",
                    "auditCheck",
                    "enhance1Check",
                    "Seal",
                    "Bridge",
                    "Step2",
                    "Step3",
                    "Repair",
                    "Faithful",
                    "Check17",
                    "Check16",
                )
                and candidates
            ):
                gate = binding(mods, list(dict.fromkeys(candidates[::-1]))[:9], route["source"])
                report = basis.rows.run_lean(compiler, root, ["--stdin"], gate)
                basis.rows.audit(report, ["ortopiaBound"])
                states = re.findall(
                    r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", report
                )
                if states in (["equivalent"], ["different"]):
                    return dict(
                        status=states[0],
                        rounds=route["origins"],
                        theorems=["ortopiaBound"],
                        modules={m: route["modules"][m] for m in mods},
                        scope="current-reference-graph",
                        gate_sha256=digest(gate.encode()),
                        audit_sha256=digest(report.encode()),
                        compiled_submission_sha256=digest(
                            (work / (route["source"] + ".lean")).read_bytes()
                        ),
                    )
                candidates = []
    return None


def prove(pid, work, compiler, notes, kind="Submission"):
    seen = set()
    with proof_limits.attempt_window(480):
        for route in index().get(pid, ()):
            if route["source"] != kind or proof_limits.expired():
                continue
            proof_limits.mark_phase("rebind-" + kind)
            try:
                with proof_limits.attempt_window(150):
                    checked = _try(route, work, compiler, seen)
                if checked and not proof_limits.expired():
                    yes = checked["status"] == "equivalent"
                    return dict(
                        problem=pid,
                        stage="lean",
                        whole=checked["status"],
                        certificate=(
                            "universal-whole-equivalence"
                            if yes
                            else "refutation-of-whole-equivalence"
                        ),
                        business_status="equivalent" if yes else "counterexample-needs-review",
                        effective_check={"fixed": checked},
                        proof_route="checked-rebinding",
                    )
            except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
                notes.append(
                    dict(rounds=route["origins"], status="inapplicable", detail=type(exc).__name__)
                )
    return None


PILOT = {
    "P0029": "b1a09913adfe106980e68ba430b9488e06f2c369fbdfeffdcd95817e095e759a",
    "P0433": "68474e2df227390fd817824145c948ab733a8dd177e8f83020fab512a10ccecd",
}
