"""Replay interpretation and decoder theorems against the active submission.

A theorem about an interpreted model has its own scope.  It neither overwrites
the raw graph result nor certifies a natural-language manuscript.  In
particular, theorems about a second transcription are diagnostics only.
"""

from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis
from . import templates


# Classification of the theorem *targets*, not a table of grades. The source
# IDs and proof bodies are checked by the existing, pinned template reader.
_SCOPES = {
    "lossless-decoder": "0058 0080 0172",
    "domain-restricted": "0009 0013 0027 0028 0072 0123 0160 0179 0183 0189 0347 0360 0412 0500",
    "alternative-reference": (
        "0047 0081 0104 0114 0124 0152 0154 0159 0174 0190 0363 0415 "
        "0445 0459 0490 0501 0529"
    ),
    "standard-interpretation": (
        "0506 0509 0511 0514 0515 0517 0519 0524 0525 0526 0530 0531 0533 0534"
    ),
    "retranslation": (
        "0019 0059 0082 0165 0439 0449 0452 0464 0467 0468 0470 0478 "
        "0483 0484 0486 0489 0492 0495"
    ),
    "modified-model": "0455 0475 0502 0516 0527 0528",
    "partial": "0496 0522",
}
_SCOPE = {"P" + p: scope for scope, ids in _SCOPES.items() for p in ids.split()}
_LIMITS = {
    "lossless-decoder": "The input encoding and plan decoder are part of the certificate.",
    "domain-restricted": "The stated domain must be justified by the problem definition.",
    "alternative-reference": "This comparison uses a specific interpretation of the reference or candidate.",
    "standard-interpretation": "The theorem uses the stated mathematical operators and process laws.",
    "retranslation": "This theorem concerns another mathematical transcription and cannot certify this submission.",
    "modified-model": "The comparison changes feasibility or the objective and is not a live equivalence certificate.",
    "partial": "The theorem leaves an obligation or compares only some answers.",
}

# Explicit modeling choices worth surfacing when weighing an apparent
# contradiction. These notes cannot enable a proof or assign any credit.
_MEANING = {
    "P0009": "All five unit costs are nonnegative.",
    "P0013": "The minimum stored energy is nonnegative.",
    "P0027": "A trip has distinct endpoints.",
    "P0028": "Travel costs use nonnegative times and values of time.",
    "P0047": "Use connected pickup and delivery paths. The literal zero-duration cycle case remains separate.",
    "P0058": "Pad absent group/date limits with provable upper bounds and drop only the padding on output.",
    "P0072": "The stated big-M coefficients must relax inactive rows. An independent indicator model defines their bounds.",
    "P0080": "Encode unavailable aircraft at an isolated base and decode them as idle routes.",
    "P0081": "Every accepted passenger must reach a station. A disconnected zero-time cycle does not deliver them.",
    "P0104": "Apply the outage constraint in every state, including the base state. Accident-only rules are different.",
    "P0114": "The 100 percent bound is enforced for each bus. With zero routes and one departure slot the literal indexed bound disappears.",
    "P0123": "Compare nonnegative running times and direct services by station pair. Check the original time-saving indices separately.",
    "P0124": "The stations and depots coincide. Only admissible service connections are compared.",
    "P0159": "The interpreted model enforces historical demand even with no compatible bus. The literal indexed rows then disappear.",
    "P0160": "Apply the stated nonnegative battery and power limits and zero power without a facility.",
    "P0172": "Negate the log-loss input with an involutive change of convention.",
    "P0179": "Existing delay is nonnegative and only permitted swaps are defined.",
    "P0189": "A validated travel-time upper bound is required. Artificially small big-M values do not qualify.",
    "P0190": "Prepare traffic flags from valid lane and road data and check the left/right convention.",
    "P0347": "Self-distance is zero.",
    "P0360": "The initial running-time breakpoints are nonnegative.",
    "P0363": "Use connected routes. Zero-duration disconnected cycles can separate the raw graphs.",
    "P0412": "Use a nonempty route set and chronological visits with completed previous boarding.",
    "P0445": "Sale histories control the price. Separate private-seed policies are not compared.",
    "P0459": "Check the exact reference and candidate interpretation in the proof before accepting the comparison.",
    "P0490": "The first decision uses a common initial inventory convention. Different initial laws require separate validation.",
    "P0455": "The nonnegative payment must meet the finite expectation budget. Clean only null events.",
    "P0475": "Profit reconstruction replaces the declared feasibility score.",
    "P0502": "The stage-cost comparison adds an integrability guard and fixes a census convention.",
    "P0500": "The finite rank sum and its denominators must be defined.",
    "P0501": "Use ordinary limits and finite one-period expected costs.",
    "P0506": "The Brownian problem uses common probability spaces and almost-everywhere control versions. It does not cover an additional finite-network objective.",
    "P0509": "Prefix counts derive from actual arrivals strictly before the observation.",
    "P0511": "Use discounted cash flows and terminal probabilities with finite real payments.",
    "P0514": "Build consistent histories and almost-sure events from the same law.",
    "P0515": "Prices are functions of the period and available inventory.",
    "P0516": "Use inventory recursion and integrable finite payoffs.",
    "P0517": "Use past prices and sales and measurable draws with atomless marginals.",
    "P0519": "Use positive lead time and update stock from orders and demand.",
    "P0524": "Measure counting increments from the clock origin.",
    "P0525": "Use a common probability law for expectations and almost-sure events.",
    "P0526": "Use real exponentiation, allowing any shared convention for zero to the zeroth power.",
    "P0527": "Use physical path length and assume the specified travel-time limit exists.",
    "P0528": "Use actual rectangular integrals, distinguishing infinite and undefined costs.",
    "P0529": "The support consists of the specified base region and six translated copies.",
    "P0530": "Use adapted reflected paths and measurable feedback under the common law.",
    "P0531": "Lebesgue time does not charge a singleton. Adjustment costs can still include jumps.",
    "P0533": "Use Borel marginals and the finite first-moment domain.",
    "P0534": "Use the filtration generated by observed price, variance and short-rate histories.",
}
_LOCAL = frozenset(("partial", "retranslation", "modified-model"))
# Decoders which read a raw plan instead of calling the supplied observation
# function may only be used after checking its coordinate convention in Lean.
_IDENTITY = frozenset("P0058 P0080 P0104 P0124 P0154 P0174 P0179 P0189 P0415 P0506".split())
_FIRST = frozenset(("P0152", "P0445"))
_MODULES = frozenset(
    "Proof HLayer JointDef Joint Flow SplitMeasure Calc Law Upgrade Seal Repair Bridge Boundary".split()
)


def supported():
    return frozenset(_SCOPE)


def _road_modules():
    """Keep every printed time constraint. Bind only Rows and Search to this run."""
    from . import library

    path = "late/r28/P0072/plan.json"
    plan = json.loads(library._read(library.ROOT / path, library._index()[path]))
    if (plan["round"], plan["problem"], plan["inputs"]) != ("r28", "P0072", ["Submission.lean"]):
        raise ValueError("Invalid road proof plan")

    def source(name):
        file = (library.ROOT / path).with_name(name)
        return library._read(file, plan["hashes"][name])

    return {"Rows": source("Rows.lean"), "Repair": source("Search.lean")}


def _road_gate(raw):
    # Inactive travel bounds are tested on the indicator formulation, with
    # all other rows still enforced. No candidate is used to define validity.
    statement = "(p : GParam) : PlanGraph.Equivalent (Audit72.bounded32 p) (_root_.submitted p)"
    code = r"""
namespace Audit72
noncomputable section
def bounded32 (p : GParam) :=
  { WholeReference.model p with
    accepts := fun d => (WholeReference.model p).accepts d ∧ validTime d }

theorem rejected32 {p : GParam} (d : GInput p) (x : GPlan p)
    (h : (_root_.submitted p).feasible d x)
    (n : ¬ (WholeReference.model p).feasible d x) : ¬ validTime d := by
  intro m
  obtain ⟨i,j,_,r,hr,bad⟩ := witnessInvalid d x h n
  exact bad.not_le (m i j hr)

theorem senses32 (u : GParam) :
    (WholeReference.model u).sense = (_root_.submitted u).sense := by rfl

theorem compared32 """ + statement + r""" := by
  apply PlanGraph.equivalentOfTransfers
  · exact senses32 p
  · intro d hd x hx
    have q := (decisionGraph d hd.2 x ((WholeReference.model p).value d x)).mp ⟨hx,rfl⟩
    exact ⟨x,q.1,rfl,q.2⟩
  · intro d hd x hx
    have q := (decisionGraph d hd.2 x ((_root_.submitted p).value d x)).mpr ⟨hx,rfl⟩
    exact ⟨x,q.1,rfl,q.2⟩
end
end Audit72
#print axioms Audit72.rejected32
#print axioms Audit72.senses32
#print axioms Audit72.compared32
"""
    names = ["Audit72." + name for name in (
        "decisionGraph", "witnessInvalid", "bestUnderOperational", "rejected32", "senses32", "compared32"
    )]
    return b"import PlanGraph\n" + raw + code.encode(), statement, names


def _chain(pid):
    """Only compile actual dependencies of Repair, never archived model modules."""
    if pid == "P0072":
        return _road_modules()
    route = next((r for r in templates.index().get(pid, ())
                  if r["source"] == "Submission" and 15 in r["origins"]
                  and "Repair" in r["modules"]), None)
    if not route:
        raise ValueError("No pinned interpretation template")
    modules = route["modules"]
    chain = {}
    imports = set()

    def visit(name):
        if name not in _MODULES:
            raise ValueError("Unexpected interpretation dependency")
        if name in chain:
            return
        source = templates.source(modules[name])
        dependencies = re.findall(r"(?m)^import\s+(\S+)", source.decode("utf8"))
        for dep in dependencies:
            if dep in modules:
                visit(dep)
            elif dep not in {"PlanGraph", "GraphTransfer", "Submission"} and not dep.startswith("Mathlib."):
                raise ValueError("Unrecognized import")
            imports.add(dep)
        chain[name] = source

    visit("Repair")
    if pid == "P0114":
        # Retain a positive departure-slot count and zero arrival time even
        # when no route operates. Reprove against this run's Submission.
        from . import late_adapter as late
        chain["Upgrade"] = late._read(
            Path(__file__).with_name("scope32") / pid / "PositiveSlot.lean",
            "dadb79d47e977af431a7efc9a88daf0e915c048d34ffc8bff6a06ac7bafbff21",
        )
    if "Submission" not in imports:
        raise ValueError("Missing current submission import")
    return chain


# These are encodings, never a list of outcomes. The codomain may differ
# (for instance, an isolated extra airport), but the full reference input
# domain, the reported decisions and the objective are fixed by this goal.
_ENCODINGS = {
    "P0058": ("p", "fill", "strip", "result p"),
    "P0080": ("(FlightBridge.extended p)", "FlightBridge.enc", "FlightBridge.down",
              "(result p).1"),
    "P0172": ("p", "signed", "(fun _ x => x)",
              "⟨senses32 p, fun d hd => ((result p).2 d hd).2.2⟩"),
}


def _encoded_graph(pid):
    param, encode, decode, proof = _ENCODINGS[pid]
    return f"""
def publicRecovery35 {{I J P Q V : Type}}
    (ref : _root_.ModelJudge.Model I P V)
    (candidate : _root_.ModelJudge.Model J Q V)
    (encode : I → J) (decode : I → Q → P) : Prop :=
  ref.sense = candidate.sense ∧
  ∀ d, ref.accepts d → ∀ plan value,
    _root_.PlanGraph.Reachable ref d plan value ↔
      ∃ y : candidate.Raw (encode d), candidate.feasible (encode d) y ∧
        decode d (candidate.observe (encode d) y) = plan ∧
        candidate.value (encode d) y = value

theorem recovered35 (p : _root_.WholeReference.Parameter) :
    publicRecovery35 (_root_.WholeReference.model p) (_root_.submitted {param})
      {encode} {decode} := {proof}
#print axioms R15.recovered35
"""


def _base_gate(pid, raw):
    """In the trusted declaration's scope, project and recheck graph equality.

    Do not conclude equality from a condition, one direction, or a theorem
    whose conclusion concerns an independently rewritten submission.
    """
    if pid == "P0072":
        return _road_gate(raw)
    text = raw.decode("utf8")
    if text.count("theorem result ") != 1 or text.count("\nend R15") != 1:
        raise ValueError("Ambiguous interpretation theorem")
    statement = text.split("theorem result ", 1)[1].split(":=", 1)[0]
    statement = " ".join(statement.split())
    if _SCOPE[pid] in _LOCAL:
        return raw, statement, ["R15.result"]
    head, sep, target = re.split(r"(\s+:\s+(?:PlanGraph\.)?Equivalent\s+)", statement, maxsplit=1)
    if not sep or not head.startswith(("(p : GParam)", "(Ω : Type)")):
        raise ValueError("Unexpected interpretation signature")
    term = "R15.result Ω" if head.startswith("(Ω") else "R15.result p"
    if pid == "P0526":
        term += " w00"
    targets = target.split(" ∧ ")
    if pid == "P0415":
        goal = targets[1]
        if not goal.startswith(("Equivalent ", "PlanGraph.Equivalent ")):
            raise ValueError("Missing comparison with decoded plan")
        goal = goal.split(" ", 1)[1]
        term = f"({term}).2.1"
    else:
        goal = targets[0]
        if len(targets) > 1:
            term = f"({term}).1"
    goal = goal.replace("(submitted ", "(_root_.submitted ")
    if not goal.startswith("(") or "↔" in goal or "→" in goal:
        raise ValueError("Unexpected graph goal")
    signature = f"{head} : _root_.PlanGraph.Equivalent {goal}"
    # An adapter can define its own optimization direction. Require the raw
    # directions to agree independently against the two current declarations.
    gate = f"""
theorem compared32 {signature} := {term}
theorem senses32 (u : _root_.WholeReference.Parameter) :
    (_root_.WholeReference.model u).sense = (_root_.submitted u).sense := by rfl
#print axioms R15.compared32
#print axioms R15.senses32
"""
    names = ["R15.result", "R15.compared32", "R15.senses32"]
    if pid in _IDENTITY or pid in _FIRST:
        observation = "x" if pid in _IDENTITY else "Prod.fst x"
        gate += f"""
theorem observed32 (u : _root_.WholeReference.Parameter) (d : _root_.WholeReference.Input u)
    (x : (_root_.submitted u).Raw d) :
    (_root_.submitted u).observe d x = {observation} := by rfl
#print axioms R15.observed32
"""
        names.append("R15.observed32")
    if _SCOPE[pid] == "lossless-decoder":
        gate += _encoded_graph(pid)
        names.append("R15.recovered35")
    source = text.replace("\nend R15", gate + "\nend R15")
    # Show the literal counterexample alongside the interpreted theorem.
    for name in {"P0114": ["PositiveSlot32"], "P0159": ["valid", "serves", "noSubmission"]}.get(pid, ()):
        source += "\n#print axioms " + name + "\n"
        names.append(name)
    return source.encode(), signature, names


def _gate(pid, raw):
    body, claim, names = _base_gate(pid, raw)
    if _SCOPE[pid] == "standard-interpretation":
        from . import standard36
        body, names = standard36.extend(pid, body, names)
    elif _SCOPE[pid] == "domain-restricted":
        from . import domain36
        body, extra = domain36.augment(pid, body)
        names = [*names, *extra]
    return body, claim, names


PREDICATE_ALIASES = b"""import Predicates
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
"""


def _check(pid, work, compiler, root):
    chain = _chain(pid)
    raw = chain["Repair"]
    chain["Repair"], claim, names = _gate(pid, raw)
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    for p in work.glob("*.olean"):
        if p.stem not in chain and p.stem != "Submission":
            try:
                os.link(p, root / p.name)
            except OSError:
                shutil.copyfile(p, root / p.name)
    model = work / "Submission.lean"
    if (work / "Submission.olean").is_file() and model.is_file():
        shutil.copyfile(work / "Submission.olean", root / "Submission.olean")
    elif pid == "P0347" and (root / "Predicates.olean").is_file():
        # Formula submissions are compiled under Predicates. Reuse that exact
        # module, adding just the four type aliases from the common interface.
        model = work / "Predicates.lean"
        graph = basis.HERE / "PlanGraph.lean"
        for path in (graph, graph.with_name("GraphTransfer.lean")):
            if not (root / (path.stem + ".olean")).exists():
                basis.compile_module(compiler, root, path)
        chain = {"Submission": PREDICATE_ALIASES, **chain}
    else:
        raise ValueError("Missing current compiled model")
    sources, logs = {}, {}
    weaker = False
    for name, src in chain.items():
        proof_limits.mark_phase("semantic-" + name)
        filename = name + ".lean"
        def prove(code):
            (root / filename).write_bytes(code)
            return basis.rows.run_lean(compiler, root, [
                "-Dlinter.unusedVariables=false", "-o", name + ".olean", filename,
            ])

        try:
            log = prove(src)
        except (ValueError, RuntimeError):
            if name != "Repair" or proof_limits.expired():
                raise
            original, claim, required = _base_gate(pid, raw)
            if original == src:
                raise
            # A failed strengthening cannot erase a valid restricted theorem.
            src, names, weaker = original, required, True
            log = prove(src)
        if "sorryAx" in log or "declaration uses 'sorry'" in log:
            raise ValueError("Incomplete interpretation proof")
        if name == "Repair":
            basis.rows.audit(log, names)
        sources[name] = templates.digest(src)
        logs[name] = templates.digest(log.encode())
    if proof_limits.expired():
        return None
    scope = _SCOPE[pid]
    current = scope not in _LOCAL
    check = dict(
        status="equivalent" if current else "local-lemma",
        scope=scope, applies_to_submission=current, certifies_manuscript=False,
        criterion="PlanGraph.Equivalent" if current else "local",
        claim=claim, limitation=_LIMITS[scope], interpretation=_MEANING.get(pid),
        **({"extension_status": "unproved"} if weaker else {}),
        **({"recovery_claim": _encoded_graph(pid).strip()} if pid in _ENCODINGS else {}),
        theorems=names, route="interpreted-graph", audited=True,
        compiled_submission_sha256=templates.digest(model.read_bytes()),
        reference_sha256=templates.digest((work / "WholeReference.lean").read_bytes()),
        template_sha256=templates.digest(raw), module_sha256=sources, log_sha256=logs,
    )
    if current and not weaker and scope == "domain-restricted":
        from . import separation37
        proof = separation37.prove(pid, compiler, root, check)
        if proof:
            check["separation_proof"] = proof
    return check


def check_ready(pid, work, compiler, interface, *, business_receipt=None):
    """Return supplementary evidence only. Continue the raw search separately."""
    if pid not in _SCOPE or proof_limits.expired():
        return None
    if interface is None:
        if pid != "P0347":
            return None
    elif interface[0] != "WholeReference" or interface[-1] != {"fixed": "WholeReference.model p"}:
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(720), tempfile.TemporaryDirectory(prefix="ortopia-semantic-") as tmp:
            result = _check(pid, Path(work), compiler, Path(tmp))
            if business_receipt is not None and result is not None:
                from . import business_proofs
                business_proofs.attempt(pid, "default", work, compiler, business_receipt,
                                        root=Path(tmp), reuse=result)
            return result
    except (OSError, RuntimeError, KeyError, ValueError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)

