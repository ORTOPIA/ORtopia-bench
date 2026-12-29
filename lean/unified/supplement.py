"""Additional proof search on the evaluator's *current* elaborated expressions.

Existing v4.4 proof paths run first. This module never accepts a historical
receipt or a Lean proof from a submitter. Only the installed sources below
may supply tactics. A result must inhabit a fresh, fully specified goal.
"""
from functools import lru_cache
from contextvars import ContextVar

prefer_installed = ContextVar("prefer_installed", default=None)
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import proof_limits
from whole import basis

ROOT = Path(__file__).resolve().parent / "supplement"
PIN = "2eb970e09ce8eff722aeeb309790ccb75079d49e4923aea9d233393e5a0c34d3"
GRAPH = ("∀ p : _root_.WholeReference.Parameter, "
         "_root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)")
REAL = ("∀ i j k : Nat, _root_.PlanGraph.Equivalent "
        "(_root_.RealGraph31.reference i j k) (_root_.RealGraph31.candidate i j k)")
SCOPES = {
    "equivalent": (GRAPH, "verified"),
    "different": ("¬ (" + GRAPH + ")", "verified"),
    "real": (REAL, "RealGraph31.allInputs"),
    "sparse": ("¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent "
               "(WholeReference.model p) (submitted p))", "(fun h => SparseHub.mismatch (h _))"),
    "signed": ("∀ p : WholeReference.Parameter, PlanGraph.Equivalent "
               "(WholeReference.model p) (BusSignRecovery.recover p)", "BusSignRecovery.sameGraph"),
    "profit": ("∀ p : WholeReference.Parameter, PlanGraph.Equivalent "
               "(WholeReference.model p) (EquilibriumRecovery.report p)", "EquilibriumRecovery.sameReportedGraph"),
    "history": ("∀ p : WholeReference.Parameter, PlanGraph.Equivalent "
                "(HistoryRecovery.publicModel p) (submitted p)", "HistoryRecovery.verified"),
}
def digest(data):
    return sha256(data).hexdigest()


@lru_cache(maxsize=1)
def index():
    data = (ROOT / "index.json").read_bytes()
    if digest(data) != PIN:
        raise ValueError("Invalid supplement index")
    return json.loads(data)


def source(entry):
    data = (ROOT / entry["file"]).read_bytes()
    if digest(data) != entry["sha256"]:
        raise ValueError("Invalid supplement source")
    return data.decode("utf-8")


def _bind(compiler, work, entry, kind, interface, limit):
    body = source(entry)
    scope = entry["claim"]
    goal, witness = SCOPES[scope]
    if entry["file"] == "Normalize.lean":
        body = body.replace("import Submission", "import " + kind)
    check = body + "\ntheorem ortopiaSupplement : " + goal + " := " + witness
    check += "\n#print axioms ortopiaSupplement\n"
    names = ["ortopiaSupplement", *entry.get("audit", [])]
    if scope in ("equivalent", "different"):
        strict = goal.replace("_root_.PlanGraph.Equivalent", "_root_.PlanGraph.Strict.AllFeasible")
        bridge = ("fun p => _root_.PlanGraph.Strict.allFeasible_iff.mpr (ortopiaSupplement p)"
                  if scope == "equivalent" else
                  "fun h => ortopiaSupplement (fun p => _root_.PlanGraph.Strict.allFeasible_iff.mp (h p))")
        check += "\ntheorem ortopiaSupplementStrict : " + strict + " := " + bridge
        check += "\n#print axioms ortopiaSupplementStrict\n"
        names.append("ortopiaSupplementStrict")
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    with proof_limits.attempt_window(limit):
        log = basis.rows.run_lean(compiler, work, ["--stdin"], check)
        basis.rows.audit(log, names)
    ref = "Reference" if kind == "Candidate" else "WholeReference"
    return dict(criterion="PlanGraph.Equivalent", claim=scope, source=kind, interface=interface,
                theorems=names, audited=True, proof_module=entry["file"], module_sha256=entry["sha256"],
                gate_sha256=digest(check.encode()), audit_sha256=digest(log.encode()),
                compiled_submission_sha256=digest((work / (kind + ".lean")).read_bytes()),
                reference_sha256=digest((work / (ref + ".lean")).read_bytes()))


def _record(receipt, check, kind):
    claim = check["claim"]
    if claim == "real":
        if receipt.get("real_graph", {}).get("status") in ("different", "equivalent"):
            return
        receipt["real_graph"] = dict(
            status="equivalent", criterion="PlanGraph.Equivalent",
            scope="real scalars, all dimensions, all reference-admissible inputs",
            reference="RealGraph31.reference", submitted="RealGraph31.candidate",
            theorems=check["theorems"], source_sha256=check["gate_sha256"],
            log_sha256=check["audit_sha256"])
        return
    # Diagnostics concerning transformed observations do not establish the raw goal.
    if claim not in ("equivalent", "different") or receipt.get("whole") != "unknown":
        return
    positive = claim == "equivalent"
    receipt.update(whole=claim, proof_route="supplemental-plan-graph",
                   certificate="universal-whole-equivalence" if positive else "refutation-of-whole-equivalence")
    evidence = dict(check, status=claim, scope="r20-reference-only" if check["interface"] == "r20" else "reference-only")
    receipt["strict_check"] = evidence
    if positive:
        receipt["business_status"] = "equivalent"
    if not receipt.get("effective_check"):
        receipt["effective_check"] = {"fixed": evidence}
    if kind == "Predicates":
        receipt.update(judge_sha256=check["gate_sha256"], judge_log_sha256=check["audit_sha256"])


def extend(pid, work, compiler, receipt, *, kind="Submission", interface="default"):
    """Run only after normal grading. Never alter a decided strict verdict."""
    if receipt.get("stage") != "lean" or receipt.get("whole") not in ("unknown", "different"):
        return
    from . import continuation
    if receipt.get("proof_extension"):
        return
    if continuation.apply(pid, work, compiler, receipt, kind=kind, interface=interface):
        return
    if pid == "P0485" and kind == "Submission" and interface == "default":
        from . import workload_diagnostic
        workload_diagnostic.inspect(work, compiler, receipt)
        from . import workload436
        if workload436.attempt(work, receipt):
            return
    if receipt.get("variants") or receipt.get("problem") != pid:
        return
    if kind == "Predicates" and receipt.get("arithmetic_domain", {}).get("status") != "proved":
        return
    if kind == "Candidate" and receipt.get("real_graph", {}).get("status") in ("equivalent", "different"):
        return
    initial = receipt["whole"]
    phase = proof_limits.current_phase()
    attempts = []
    try:
        items = [x for x in index().get(pid, []) if x["interface"] == interface and x["kind"] == kind]
        # Try a representation-independent proof on small direct models as well.
        if initial == "unknown" and kind in ("Submission", "Predicates") and not receipt.get("semantic_check"):
            raw = (work / (kind + ".lean")).read_bytes()
            if len(raw) <= 11000 and (kind == "Predicates" or re.search(rb"Raw := fun \w+ => \(GPlan p\)\s+accepts", raw)):
                items.append(index()["*"][0])
        for entry in items:
            strict = entry["claim"] in ("different", "equivalent")
            if strict and receipt["whole"] != "unknown":
                continue
            if strict and receipt.get("effective_check", {}).get("fixed", {}).get("status") == "equivalent":
                continue
            if proof_limits.expired():
                break
            left = proof_limits.timeout_seconds()
            if left < 12:
                break
            proof_limits.mark_phase("supplement-" + entry["claim"])
            try:
                with proof_limits.attempt_window(min(115, left - 8)):
                    check = _bind(compiler, work, entry, kind, interface,
                                  25 if entry["file"] == "Normalize.lean" else 105)
                attempts.append(dict(status="proved", **check))
                _record(receipt, check, kind)
            except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
                # Failed elaboration and a missing witness carry no negative score.
                attempts.append(dict(status="inapplicable", module=entry["file"], detail=type(exc).__name__ + ": " + str(exc)[:600]))
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as exc:
        attempts.append(dict(status="unavailable", detail=type(exc).__name__ + ": " + str(exc)[:600]))
    finally:
        proof_limits.mark_phase(phase)
    if attempts:
        receipt["proof_extension"] = dict(previous_whole=initial, attempts=attempts,
                                          index_sha256=PIN, certifies_manuscript=False)

def module_kind(module, rules):
    if module == "WholeReference" and rules == {"fixed": "WholeReference.model p"}:
        return "Submission"
    if module == "AllocationVariants" and set(rules) == {"divisible", "wholeUnits"}:
        return "AllocationVariants"
    return None


def early(pid, work, compiler, kind, interface="default"):
    """The existing replay-first switch is optional. A miss resumes native search."""
    from whole import reviewed_proofs
    priority = prefer_installed.get()
    if priority is None:
        priority = reviewed_proofs.REPLAY_FIRST
    if not kind or not priority:
        return None
    from . import continuation
    try:
        registered = continuation.index().get(pid)
        strict = any(e["claim"] in ("equivalent", "different") for e in index().get(pid, ()))
    except (OSError, ValueError, KeyError):
        return None
    import os
    independent = (pid == "P0485" and interface == "default" and
                   bool(os.environ.get("ORTOPIA_BROWNIAN_HOME")))
    if not registered and not strict and not independent:
        return None
    draft = dict(problem=pid, stage="lean", whole="unknown")
    if kind == "AllocationVariants":
        draft["variants"] = dict(divisible="unknown", wholeUnits="unknown")
    extend(pid, work, compiler, draft, kind=kind, interface=interface)
    if draft["whole"] not in ("equivalent", "different", "convention-dependent"):
        return None
    draft["strict_search"] = "replayed"
    return draft


def formula(pid, work, compiler, base, verdict, kind):
    if kind == "Candidate" and base.get("nonarithmetic_counterexample", {}).get("status") == "different":
        if verdict == "unknown":
            verdict = "different"
            base["strict_check"] = base["nonarithmetic_counterexample"]
            base["certificate"] = "refutation-of-whole-equivalence"
    record = dict(base, stage="lean", whole=verdict, problem=pid)
    extend(pid, work, compiler, record, kind=kind)
    for key in ("proof_extension", "strict_check", "proof_route", "effective_check",
                "additional_proof_error", "certificate", "business_status",
                "judge_sha256", "judge_log_sha256", "nonarithmetic_counterexample",
                "real_graph"):
        if key in record:
            base[key] = record[key]
    return record["whole"]


def describe(r):
    """A graph refutation does not by itself prove a statement-level mismatch."""
    strict = r.get("whole", "unknown") if r.get("stage") == "lean" else "not-graded"
    if strict not in ("equivalent", "different", "convention-dependent", "not-graded"):
        strict = "unknown"
    proof = r.get("proof_extension", {})
    attempts = proof.get("attempts", [])
    accepted = [x for x in attempts if x.get("status") == "proved" and x.get("audited")]
    if (r.get("proof_route") or "").startswith("supplemental-plan-graph") and strict != "unknown":
        origin = "additional-lean"
    elif strict in ("equivalent", "different", "convention-dependent"):
        origin = "native-lean"
    elif r.get("submission_infeasibility", {}).get("status") == "proved":
        origin = "component-only"
    elif strict == "not-graded":
        origin = "not-run"
    else:
        origin = "unresolved"
    main = r.get("business_check", r["automatic_check"])
    r["unified_check"] = dict(
        graph=strict, graph_criterion="PlanGraph.Strict.AllFeasible",
        statement=main["verdict"], statement_source=r["primary_check"],
        proof=origin, scope="reference-only" if r.get("interface", "default") == "default" else "r20-reference-only",
        additional_theorems=[name for item in accepted for name in item["theorems"]],
        pending_rows=bool(r.get("mathematical_rows") or r.get("unscored_components")),
        submission_sha256=r.get("submission_sha256"), certifies_manuscript=False)
