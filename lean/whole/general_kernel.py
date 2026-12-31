"""Certify a submitted whole model against a pinned reference, independently of rows.

Only compile_model's trusted output enters this module. No public entry point accepts
Lean expressions, proof scripts, raw imports, or the compiled dictionary from a caller.
"""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import admissible29, basis, boundary_probes, graph_arithmetic, measure_inputs, transfer_extensions
from whole.open_helpers import TACTIC
from evaluation.counterexample_budget import get_budget

CORE = (basis.LEAN / "lean_equivalence/ModelJudge.lean", basis.LEAN / "Reformulation.lean",
        basis.LEAN / "evaluation/Pilot.lean", Path(__file__).with_name("PlanGraph.lean"),
        Path(__file__).with_name("GraphTransfer.lean"))
OPTIONS = """set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
"""

def _core(lean, cache):
    """Publish only a complete set of modules, scoped to this compiler and source."""
    exe = shutil.which(str(lean)) or str(lean)
    key = sha256(str(Path(exe).resolve()).encode())
    key.update(str(Path(exe).stat().st_mtime_ns).encode())
    for file in CORE:
        key.update(file.read_bytes())
    cache.mkdir(parents=True, exist_ok=True)
    target = cache / ("core-" + key.hexdigest())
    if not target.is_dir():
        with tempfile.TemporaryDirectory(dir=cache) as temp:
            build = Path(temp) / "build"
            build.mkdir()
            for file in CORE:
                basis.compile_module(lean, build, file)
            try:
                build.rename(target)
            except OSError:
                if not target.is_dir():
                    raise
    return target


def _prepare(pid, folder, lean, work, state):
    if state == "pilot-reference":
        basis.pilot.prepare_reference(pid, lean, work)
        runtime = basis.with_mathlib(lean) if pid == "P0411" else lean
        basis.compile_module(runtime, work, basis.LEAN / "evaluation" / pid / "Probe.lean")
        return ("Reference", "Contract.Parameter", "Contract.Data", "Contract.Plan",
                "p.num.R", {"fixed": "Contract.asModel p (Reference.model p)"})
    if state == "paper-reference":
        basis.native_runner(pid, lean, folder, work)
        return ("WholeReference", "WholeReference.Parameter", "WholeReference.Input",
                "WholeReference.Plan", "WholeReference.Value p", {"fixed": "WholeReference.model p"})
    if pid != "P0462":
        raise ValueError(f"{pid}: no pinned reference or conditional rule")
    source = folder / "lean/AllocationVariants.lean"
    basis.verify_allocation_conventions(folder)
    (work / "AllocationWitness.txt").write_bytes((folder / "lean/RouteCounterexample.lean").read_bytes())
    basis.compile_module(basis.with_mathlib(lean), work, source)
    rules = {r: "AllocationVariants.model ." + r + " p" for r in ("divisible", "wholeUnits")}
    return ("AllocationVariants", "Nat", "AllocationVariants.Input", "AllocationVariants.Plan", "ℝ", rules)


def _point(pid, depth, number=0):
    # Each term either elaborates at the required dependent type or the enclosing
    # proof branch fails. A synthesized parameter is indispensable for a refutation.
    if pid == "P0498":
        return "exact (⟨2, 1, 1, by decide⟩ : GParam)"
    atom = f"first | exact {number} | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default"
    result = atom
    for _ in range(depth):
        result = atom + f" | (intros; solve | exact {number} | exact default | rfl | decide) | (constructor <;> ({result}))"
    return result


def _domain_guards(compiled, rules):
    # A guarded read is valid only if the reference implies the array is
    # nonempty under every applicable contract. Verify this before grading.
    return "".join(
        f"example (p : GParam) (d : GInput p) (hd : ({gold}).accepts d) : "
        f"0 < {bound} := by ortopia_from hd\n"
        for bound in compiled.get("nonempty_indices", ())
        for gold in rules.values()
    )


def _model(compiled):
    # Only the reference supplies mathematical hypotheses. Discard any submitted
    # input filter before elaboration, including in additional witness searches.
    sense = compiled.get("sense_term") or "." + compiled["sense"]
    return f"""def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => {compiled['raw_type']}
  accepts := fun _ => True
  feasible := fun d x => {compiled['feasible']}
  observe := fun d x => {compiled['observe']}
  value := fun d x => {compiled['value']}
  sense := {sense}
"""


def _transfer(defs, maps, algebra):
    # Focus each obligation separately. In particular, do not sort an entire
    # conjunction to prove one projection, or normalize hx to prove an objective.
    basic = "first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx"
    close = (f"{basic} | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ "
             # hd is always the reference's input predicate, in both directions.
             f"| ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) "
             f"| ortopia_try 40000 => (simpa only [{defs}] using hx) "
             f"| ortopia_try 50000 => (simp only [{defs}, {algebra}] <;> first | rfl | ac_rfl) "
             f"| ortopia_try 80000 => (simp only [{defs}, and_true, true_and, and_self, {algebra}] "
             f"at hx ⊢ <;> ({basic})) "
             # Nested conjunctions below Or/Exists may need congruence.
             f"| ortopia_try 12000 => (simpa only [{defs}, and_assoc, and_left_comm, and_comm] using hx)")
    return "      first\n" + "".join(
        f"      | ortopia_try 250000 => (refine ⟨{lift}, ?_, ?_, ?_⟩ <;> ({close}))\n" for lift in maps)


def _outcome_probe(pid, defs, extra, left, right, which, decision=None):
    # Negate attainment on the opposing model, excluding *every* private lift.
    pilot = basis.pilot.has_reference(pid)
    parameter = "exact Probe.p" if pilot else _point(pid, 2, 1)
    data = "exact Probe.d" if pilot else _point("", 2)
    if decision is None:
        decision = "first | exact Probe.x | " + _point("", 2) if pilot else _point("", 2)
        admission = f"solve | trivial | simp [{defs}{extra}] | decide"
    else:
        # Both inclusion directions must use the very same admissible input.
        parameter = "exact (admitted.get (by rfl)).1"
        data = "exact (admitted.get (by rfl)).2.val"
        admission = "exact (admitted.get (by rfl)).2.property"
        defs += ", admitted, sampleInput, Option.get"
    return f"""  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : ({left} p).Raw d)
      (hi : (gold p).accepts d) (hx : ({left} p).feasible d x)
      (hn : ¬ PlanGraph.Reachable ({right} p) d (({left} p).observe d x) (({left} p).value d x)) =>
      PlanGraph.{which} (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · {parameter}
    · {data}
    · try dsimp only [{defs}]
      {decision}
    · {admission}
    · solve | trivial | simp [{defs}{extra}] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [{defs}] at hplan hv
      try subst y
      solve | contradiction | simp [{defs}{extra}] at hv hy
"""


def _find(pid, gold, extra_defs, unfold=(), *, mathlib=False, extended=True, helpers_to_open=()):
    defs = ", ".join(["gold", "submitted", *extra_defs])
    algebra = ("sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one"
               if mathlib else "Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.zero_add, Nat.add_zero")
    pilot = basis.pilot.has_reference(pid)
    point = "exact Probe.p" if pilot else _point(pid, 2)
    direction_cases = ""
    if pid == "P0448":
        for primal in ("false", "true"):
            direction_cases += f"""  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := ⟨0, 0, 0, fun _ => 0, {primal}⟩
    have clash := (h p).1
    solve | cases clash
"""
    forward = _transfer(defs, ("x", "(x, 0)", "(x, ())", "(x, false)", "(x, default)", "x.1", "x.2"), algebra)
    backward = _transfer(defs, ("x", "x.1", "x.2", "(x, 0)", "(x, ())", "(x, false)", "(x, default)"), algebra)
    extra = "".join(", " + name for name in unfold)
    outcomes = (_outcome_probe(pid, defs, extra, "gold", "submitted", "refOnly")
                + _outcome_probe(pid, defs, extra, "submitted", "gold", "candOnly"))
    deps, helpers, alternatives = transfer_extensions.alternatives(pid) if extended else ((), "", "")
    # A contract over Nat can reuse a problem ID without importing Mathlib.
    # Its search must not emit the real-valued auxiliary lemmas.
    if not mathlib and any(name.startswith("Mathlib") for name in deps):
        helpers = alternatives = ""
    probes, boundary = boundary_probes.alternatives(pid) if extended else ("", "")
    normalize = graph_arithmetic.alternatives(pid, defs, helpers_to_open) if extended and mathlib else ""
    if normalize:
        helpers += graph_arithmetic.STEPS
    if "ortopia_open " in helpers + alternatives:
        helpers = TACTIC + helpers
    return f"""def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}
{helpers}
{probes}
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · {point}
{direction_cases}{boundary}{alternatives}  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
{forward}    · intro d hd x hx
{backward}  | ortopia_try 120000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    · intro d hd y v
      solve
      | rfl
      | ortopia_try 80000 => (simp only [PlanGraph.Reachable, {defs}, exists_prop, exists_and_left])
      | simp only [{defs}] at hd
        simp [PlanGraph.Reachable, {defs}, hd]
{normalize}{outcomes}  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _seed_term(number, *, flip_bool=False):
    # Prefer the requested scalar even underneath functions and products.
    # Dependent structures with impossible side conditions simply fail this trial.
    boolean = "true" if bool(number % 2) != flip_bool else "false"
    atom = f"first | exact ({number}) | exact {boolean} | exact () | exact Pilot.integers | exact Int"
    scalar = f"{atom} | infer_instance | exact default"
    level = scalar
    for _ in range(2):
        level = (atom + f" | (intros; solve | exact ({number}) | exact {boolean})"
                 + f" | (solve | constructor <;> ({level})) | infer_instance | exact default")
    return level


def _sample_source(pid, gold, defs, unfold, seed, index, *, numeric=False):
    # Positive rates often coexist with false diagonal arcs. Vary the flags
    # independently on repeated scalar levels, keeping the same 32 seeds.
    p, d, x = seed
    defaults = (_seed_term(p), _seed_term(d, flip_bool=(d, x) in ((1, 0), (0, 2))), _seed_term(x))
    param, data, decision = boundary_probes.sample(pid, seed, defaults)
    helpers, param, data, decision, proof = admissible29.sample(pid, seed, (param, data, decision))
    if pid == "P0082":
        helpers, param, data, decision, proof = measure_inputs.sample(seed)
    if pid == "P0498":
        param = _point(pid, 2)
    if basis.pilot.has_reference(pid):
        param += " | exact Probe.p"
    simp = ", ".join(["gold", "submitted", *defs])
    extra = "".join(", " + n for n in unfold)
    reduce_input = "first | norm_num | decide" if numeric else "decide"
    left = _outcome_probe(pid, simp, extra, "gold", "submitted", "refOnly", decision)
    right = _outcome_probe(pid, simp, extra, "submitted", "gold", "candOnly", decision)
    return f"""namespace Trial{index}
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}
{helpers}def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 50000 =>
    refine some ⟨?_, ?_⟩
    · {param}
    · {data}
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1, z.2, ?_⟩
    solve {proof}{boundary_probes.admission(pid, seed)}| trivial | (simp [z, sampleInput, Option.get, {simp}{extra}] <;> ({reduce_input})) | decide
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (bad : (gold p).sense ≠ (submitted p).sense) => bad (h p).1) ?_ ?_
    · {param}
    · intro clash
      solve | cases clash
{left}{right}  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""


def _seeds():
    for data, raw in ((0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (-1, 1), (1, -1), (2, 2)):
        for parameter in (1, 2, 0, 3):
            yield parameter, data, raw


_RESOURCE = re.compile(r"out of memory|memory limit|stack overflow|deep recursion|maximum recursion depth|"
                       r"maximum (?:number of )?heartbeats|deterministic.*timeout|maximum memory|"
                       r"Lean exited with (?:-1073741571|3221225725|137|-9)\b", re.I)


class _SampleDetail(tuple):
    """Keep the existing three-item contract and expose the audited indices."""

    def __new__(cls, constructed, admitted, witness):
        accepted = [i for i, flag in enumerate(admitted) if flag == "true"]
        item = super().__new__(cls, (constructed.count("true"), len(accepted), witness))
        item.admitted_indices = accepted
        return item


def _proof_result(compiler, work, source, samples=0):
    try:
        # A tactic (or the kernel reducing its term) can get stuck outside
        # heartbeat checks. Leave time for independent proof routes.
        with proof_limits.attempt_window(300 if samples else 720):
            output = basis.rows.run_lean(compiler, work, ["--stdin"], source)
    except subprocess.TimeoutExpired:
        return "unknown", None, "timeout" if proof_limits.expired() else "attempt-timeout"
    except ValueError as error:
        # The submission has already typechecked. A broken probe is never evidence
        # against it, even if Lean's recovery printed a status using sorryAx.
        reason = str(error)
        if re.search(r"maximum recursion depth|deep recursion", reason, re.I):
            return "unknown", None, "recursion-depth"
        if _RESOURCE.search(reason):
            return "unknown", None, "resource-limit"
        if re.search(r"unknown (?:module prefix|package)|object file .* does not exist|"
                     r"no such file or directory|cannot find (?:module|file)", reason, re.I):
            return "unknown", None, "dependency-unavailable: " + reason[:600]
        # Avoid burying the real error beneath a long series of warnings.
        start = re.search(r"(?m)^.*?:\d+:\d+: error:", reason)
        if start:
            reason = reason[start.start():]
        return "unknown", None, "proof-search-error: " + reason[:600]
    try:
        names = [f"Trial{i}.finding" for i in range(samples)] if samples else ["finding"]
        basis.rows.audit(output, names)
        states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", output)
        if len(states) != len(names):
            raise ValueError("missing or ambiguous kernel verdict")
        if samples:
            basis.rows.audit(output, [f"Trial{i}.admitted" for i in range(samples)])
            flags = re.findall(r"(?m)^(true|false)\s*$", output)
            if len(flags) != 2*samples or "equivalent" in states:
                raise ValueError("missing or ambiguous sample construction/admission flags")
            constructed, admitted = flags[::2], flags[1::2]
            if any(a == "true" and c != "true" for c,a in zip(constructed, admitted)):
                raise ValueError("admission without a constructed input")
            witness = states.index("different") if "different" in states else None
            detail = _SampleDetail(constructed, admitted, witness)
            return ("different" if witness is not None else "unknown"), detail, None
        if "#print axioms rowsForward\n" in source:
            from whole.solver_sections import PARTS
            basis.rows.audit(output, PARTS)
            flags = re.findall(r"(?m)^(true|false)\s*$", output)
            if len(flags) != len(PARTS) or states[0] == "different":
                raise ValueError("missing or ambiguous transfer component evidence")
            evidence = dict(zip(PARTS, (flag == "true" for flag in flags)))
            if states[0] == "equivalent" and not all(evidence.values()):
                raise ValueError("partial transfer cannot certify equivalence")
            return states[0], evidence, None
        return states[0], None, None
    except ValueError as error:
        return "unknown", None, "certificate-audit-error: " + str(error)[:600]


def _check_identity(pid, work, compiler, options, transfer):
    """Keep the identity-graph proof independent of a successful plan decoder."""
    from unified import separate30

    if transfer.get("whole") != "unknown":
        return
    fixed = transfer.get("effective_check", {}).get("fixed", {})
    strict = fixed.pop("identity_graph", None)
    if (strict and strict["status"] == "different"
            and strict["compiled_submission_sha256"] == fixed["compiled_submission_sha256"]
            and strict["reference_sha256"] == fixed["reference_sha256"]):
        transfer.update(whole="different", strict_check=strict,
                        certificate="refutation-of-whole-equivalence")
        return
    if transfer.get("scope") != "plan-decoder":
        return
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(100):
            found = separate30.check_ready(pid, work, compiler)
            if found:
                strict = found["strict_check"]
            else:
                numeric = isinstance(compiler, basis.rows.LeanWithImports)
                source = (work / "WholeReference.lean").read_text(encoding="utf8")
                imports, _, _ = transfer_extensions.alternatives(pid)
                if not numeric:
                    imports = tuple(name for name in imports if not name.startswith("Mathlib"))
                if numeric:
                    imports = (*imports, *graph_arithmetic.IMPORTS)
                code = "".join("import " + name + "\n" for name in dict.fromkeys(imports))
                code += "import PlanGraph\nimport GraphTransfer\nimport Submission\n" + options
                code += _find(pid, "WholeReference.model p", ["WholeReference.model"],
                              mathlib=numeric, helpers_to_open=graph_arithmetic.helpers(source))
                status, _, issue = _proof_result(compiler, work, code)
                if issue or status not in ("different", "equivalent"):
                    return
                strict = dict(status=status, route="identity-graph", criterion="PlanGraph.Equivalent",
                              theorems=["finding"], source_sha256=sha256(code.encode()).hexdigest(),
                              compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                              reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest())
            if proof_limits.expired():
                return
            transfer.update(whole=strict["status"], strict_check=strict,
                            certificate=("universal-whole-equivalence" if strict["status"] == "equivalent"
                                         else "refutation-of-whole-equivalence"))
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        return
    finally:
        proof_limits.mark_phase(phase)


def prepare_submission(pid, work, compiler, interface, compiled):
    """Elaborate the same typed AST for native and source-contract checks."""
    module, param, inp, plan, val, rules = interface
    imports = compiled.get("imports", ())
    header = "\n".join("import " + m for m in dict.fromkeys([module, "Pilot", "Reformulation", *imports]))
    # Scope selection follows the referee compiler's trusted operation registry.
    options = OPTIONS
    if isinstance(compiler, basis.rows.LeanWithImports):
        options = ("set_option linter.unnecessarySeqFocus false\n"
                   "set_option linter.unreachableTactic false\n") + options
    header += "\n" + options
    header += (f"abbrev GParam := {param}\nabbrev GInput := {inp}\nabbrev GPlan := {plan}\n"
               f"abbrev GValue (p : GParam) := {val}\n")
    # Dependency/setup errors belong to the judge, even if a submission happens
    # to use an operation requiring that package. Check the interface first.
    support = header + "end\n"
    support_file = work / "InputContract.lean"
    proof_limits.mark_phase("input-contract")
    if not support_file.exists() or support_file.read_text(encoding="utf8") != support:
        support_file.write_text(support, encoding="utf8")
        basis.rows.run_lean(compiler, work, ["-o", "InputContract.olean", support_file.name])
    source = "import InputContract\n" + options
    # Only the finite sum/product binders emit ∑ or ∏. List.sum uses
    # ordinary function application and its module does not define the scope.
    if "Mathlib.Algebra.BigOperators.Fin" in imports:
        source += "open scoped BigOperators\n"
    guards = _domain_guards(compiled, rules)
    if guards:
        source = "import GraphTransfer\n" + source + guards
    if compiled.get("dispatch_trace"):
        source += (Path(__file__).parent / "reformulation/DispatchEvents.lean").read_text(encoding="utf8") + "\n"
    from unified import counter41
    source += counter41.declarations(pid, compiled.get("mathematical_rows"))
    source += _model(compiled) + "end\n"
    (work / "Submission.lean").write_text(source, encoding="utf8")
    proof_limits.mark_phase("submission")
    try:
        basis.rows.run_lean(compiler, work, ["-o", "Submission.olean", "Submission.lean"])
    except ValueError as error:
        # The contestant controls the terms, not the referee or its imports.
        if _RESOURCE.search(str(error)) or str(error).startswith("Lean exited with "):
            return {"problem": pid, "stage": "referee-resource-limit", "whole": "not-graded",
                    "reason": str(error)[:1000]}
        return {"problem": pid, "stage": "validation", "whole": "invalid-submission", "reason": str(error)}
    return options


def _one(pid, work, compiler, interface, compiled):
    module, _, _, _, _, rules = interface
    options = prepare_submission(pid, work, compiler, interface, compiled)
    if isinstance(options, dict):
        return options
    from unified import supplement, counter41
    mode = supplement.module_kind(module, rules)
    receipt = supplement.early(pid, work, compiler, mode)
    if receipt is None:
        receipt = _prove_current(pid, work, compiler, interface, compiled, options)
        if mode:
            supplement.extend(pid, work, compiler, receipt, kind=mode)
    if receipt.get("stage") == "lean":
        from unified import business_proofs, semantic32
        if module == "WholeReference" and rules == {"fixed": "WholeReference.model p"}:
            receipt["lean_binding"] = {
                "compiled_submission_sha256": sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                "reference_sha256": sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
            }
        elif module == "Reference" and rules == {"fixed": "Contract.asModel p (Reference.model p)"}:
            receipt["pilot_binding"] = {
                name: sha256((work / name).read_bytes()).hexdigest()
                for name in ("Submission.lean", "Contract.lean", "Reference.lean", "Pilot.lean")
            }
        elif module == "AllocationVariants":
            receipt["allocation_binding"] = {
                name: sha256((work / name).read_bytes()).hexdigest()
                for name in ("Submission.lean", "AllocationVariants.lean")
            }
            if "allocation_proof" in receipt:
                assert receipt["allocation_proof"]["binding"] == receipt["allocation_binding"]
        if "lean_binding" in receipt:
            counter41.attempt(pid, work, compiler, compiled, receipt)
        interpreted = semantic32.check_ready(pid, work, compiler, interface, business_receipt=receipt)
        if interpreted is not None:
            receipt["semantic_check"] = interpreted
        if "business_attempt" not in receipt:
            business_proofs.attempt(pid, "default", work, compiler, receipt)
        if mode == "Submission" and receipt.get("proof_extension"):
            from unified import scope_notes
            scope_notes.inspect(pid, work, compiler, receipt)
        if "lean_binding" in receipt:
            from whole import scope_audit
            local = scope_audit.inspect(work, compiler, "Submission")
            if local is not None:
                receipt["scope_evidence"] = local
    return receipt


def _prove_current(pid, work, compiler, interface, compiled, options):
    module, param, inp, plan, val, rules = interface
    if (module == "AllocationVariants" and rules ==
            {r: "AllocationVariants.model ." + r + " p" for r in ("divisible", "wholeUnits")}):
        from whole import pair_proofs
        ev = pair_proofs.allocation_gate(work, compiler)
        if ev:
            return dict(problem=pid, stage="lean", whole="convention-dependent",
                        variants={"divisible": "equivalent", "wholeUnits": "different"},
                        certificate="conditional-variant-proofs", allocation_proof=ev,
                        criterion="lean-plan-1", scope="reference-only", business_status="requires-review")
    if module == "Reference" and rules == {"fixed": "Contract.asModel p (Reference.model p)"}:
        from whole import pilot_numeric
        numeric = pilot_numeric.attempt(pid, work, compiler)
        if numeric:
            return numeric
    imports = compiled.get("imports", ())
    # Only try additional theorems after type-checking this exact submission.
    from unified import (arrival31, clock59, gap31, live, observables31, pipeline,
                         r20_evidence, real31_extra, replacement31, scoped31)
    if module == "WholeReference" and list(rules) == ["fixed"]:
        from whole import pair_proofs
        if rules["fixed"] == "WholeReference.model p":
            checked = pair_proofs.attempt(pid, work, compiler)
            if checked:
                return checked
        witness = real31_extra.check_ready(pid, work, compiler)
        if witness:
            return witness
    from unified import separation37
    for driver in (separation37, scoped31, arrival31, r20_evidence, replacement31, gap31, clock59, observables31):
        transfer = driver.check_ready(pid, work, compiler, interface)
        if transfer:
            _check_identity(pid, work, compiler, options, transfer)
            return transfer
    # A graph refutation does not preclude a valid business decoder.
    direct = live.check_ready(pid, work, compiler, interface)
    if direct and direct["whole"] == "equivalent":
        return direct
    if not direct and module == "WholeReference" and list(rules) == ["fixed"]:
        from unified import strict34
        witness = strict34.standalone(pid, work, compiler)
        if witness:
            return witness
    score = None
    if module == "WholeReference":
        from unified import objective
        score = objective.check(pid,work,compiler,compiled)
        if score and score.get("whole") == "different":
            return score
    additional, diagnostics = pipeline.prove(pid, work, compiler, module)
    if score and score.get("graph_refutation"):
        diagnostics.append(score)
    if additional is not None:
        if direct:
            if additional["whole"] == "equivalent":
                raise ValueError("Conflicting strict results on the same submission")
            if additional.get("whole") == "unknown" and additional.get("certificate"):
                additional["interpretation_certificate"] = additional["certificate"]
            additional.update(whole="different",certificate="refutation-of-whole-equivalence")
            additional.setdefault("strict_check",direct["effective_check"]["fixed"])
        return additional
    if direct:
        diagnostics.insert(0, {"graph_refutation": direct})
    defs = {"WholeReference": ["WholeReference.model"], "Reference": ["Contract.asModel", "Reference.model"],
            "AllocationVariants": ["AllocationVariants.model"]}[module]
    results = {}
    unfold = ["Probe.d", "Probe.x", "Probe.p", "Pilot.sum", "Pilot.binary"] if module == "Reference" else []
    helpers_to_open = ()
    if module == "WholeReference":
        source = (work / "WholeReference.lean").read_text(encoding="utf8")
        helpers_to_open = graph_arithmetic.helpers(source)
        unfold = ["WholeReference." + n for n in ("legal", "rows", "next", "accepts", "feasible")
                  if re.search(r"^(?:noncomputable\s+)?def\s+" + n + r"\s", source, re.M)]
    budget = get_budget()
    from whole import business_graph, effective_search
    effective = {}
    decoded = {}
    obstruction = {}
    attempts = {}
    common_trace = {}
    if (module == "AllocationVariants" and isinstance(compiler, basis.rows.LeanWithImports)
            and rules == {r: "AllocationVariants.model ." + r + " p" for r in ("divisible", "wholeUnits")}
            and not proof_limits.expired()):
        from whole import solver_search
        # A single countermodel quantified over the rule refutes both
        # variants. An unsuccessful attempt leaves each ordinary search intact.
        prefix = "import PlanGraph\nimport GraphTransfer\nimport Submission\n" + options
        common, common_trace = solver_search.separate_allocation(_proof_result, compiler, work, prefix, compiled)
        if failure := solver_search.audit_error(common_trace):
            return {"problem": pid, "stage": "certificate-audit-error", "whole": "not-graded",
                    "reason": failure}
        if common == "different":
            for rule in rules:
                results[rule] = common
                attempts[rule] = dict(attempted=1, completed=1, constructible_inputs=1,
                                      admitted_inputs=1, solver_search=common_trace)
    for rule, gold in rules.items():
        if rule in results:
            continue
        probe_import = "import Probe\n" if module == "Reference" else ""
        prefix = "import PlanGraph\nimport GraphTransfer\nimport Submission\n" + probe_import + options
        mathlib = isinstance(compiler, basis.rows.LeanWithImports)
        proof = _find(pid, gold, defs, unfold, mathlib=mathlib, helpers_to_open=helpers_to_open)
        proof_limits.mark_phase("whole-graph-proof")
        imports, _, _ = transfer_extensions.alternatives(pid)
        if not mathlib:
            imports = tuple(name for name in imports if not name.startswith("Mathlib"))
        if mathlib:
            imports = (*imports, *graph_arithmetic.IMPORTS)
        extensions = "".join("import " + name + "\n" for name in dict.fromkeys(imports))
        extra = business_graph.check(pid, compiler, work, extensions + prefix, gold)
        # An exact certificate is checked against the very same whole-graph
        # proposition as the subsequent search. If it closes that goal,
        # spending time on counterexamples cannot add evidence.
        if (module == "WholeReference" and not extra and not direct
                and not any("graph_refutation" in n for n in diagnostics)):
            from whole import reviewed_proofs
            proof_limits.mark_phase("exact-reformulation")
            try:
                checked = reviewed_proofs.prove(pid, compiler, work, extensions + prefix,
                                                 gold, compiled, exact_only=not reviewed_proofs.replay_first())
            except (OSError, ValueError, subprocess.TimeoutExpired):
                checked = None
            if checked is not None:
                effective[rule] = checked
                exact_graph = "reviewedBoth" in checked["theorems"]
                results[rule] = "equivalent" if exact_graph else "unknown"
                attempts[rule] = dict(attempted=0, completed=0, constructible_inputs=0,
                                      admitted_inputs=0, proof_replay=checked["theorems"],
                                      strict_search="proved" if exact_graph else "not-requested")
                continue
        cost = business_graph.boundedness(pid, compiler, work, extensions + prefix, gold)
        if cost is not None:
            obstruction[rule] = cost
        proof_limits.mark_phase("whole-graph-proof")
        if extra is not None:
            decoded[rule] = extra
        # A refuted identity graph may still admit a different business decoder.
        bound_refutation = next((n["graph_refutation"] for n in diagnostics if "graph_refutation" in n), None)
        counts = {"attempted": 0, "completed": 0, "constructible_inputs": 0, "admitted_inputs": 0}
        if common_trace:
            counts.update(attempted=1, solver_search=common_trace)
        fixed = mathlib and module == "WholeReference" and rules == {"fixed": "WholeReference.model p"}
        searched = False
        status, issue = ("different" if bound_refutation is not None else "unknown"), None
        if fixed and status == "unknown" and not proof_limits.expired():
            from whole import solver_search
            # Two graph attempts can consume 720 seconds each. Try the same
            # bounded blocks first for recognizable structures. On a miss,
            # retain the ordinary searches under the original deadline.
            if solver_search.prioritize(work, source, compiled):
                searched = True
                status, issue = solver_search.search_fixed(
                    _proof_result, compiler, work, prefix, source, compiled, budget, counts)
        if status == "unknown" and issue is None:
            proof_limits.mark_phase("whole-graph-proof")
            status, _, issue = _proof_result(compiler, work, extensions + prefix + proof)
        if issue and issue.startswith("certificate-audit-error:"):
            return {"problem": pid, "stage": issue.partition(":")[0], "whole": "not-graded", "reason": issue}
        if issue:
            counts["fast_search_issue"] = issue
        if issue and (issue in ("recursion-depth", "attempt-timeout") or
                      issue.startswith(("proof-search-error:", "dependency-unavailable:"))):
            # Retry without optional extensions. An exhausted reflexivity
            # check or failed auxiliary lemma must not reject the submission.
            proof_limits.mark_phase("whole-graph-recovery")
            fallback = _find(pid, gold, defs, unfold, mathlib=False, extended=False)
            status, _, issue = _proof_result(compiler, work, prefix + "set_option maxRecDepth 3072\n" + fallback)
            if issue:
                counts["recovery_issue"] = issue
            if issue and issue.startswith(("dependency-unavailable:", "certificate-audit-error:")):
                return {"problem": pid, "stage": issue.partition(":")[0], "whole": "not-graded", "reason": issue}
        if status == "unknown" and issue not in {"timeout", "resource-limit"}:
            status, counts["extended_search"] = pipeline.search(
                pid, work, compiler, interface, compiled, rule, gold)
        if (status == "unknown" and issue not in {"timeout", "resource-limit"}
                and module == "Reference" and rules == {"fixed": "Contract.asModel p (Reference.model p)"}
                and not proof_limits.expired()):
            from whole import solver_search
            status, trace = solver_search.prove_contract(_proof_result, compiler, work, prefix)
            counts["solver_search"] = trace
            if failure := solver_search.audit_error(trace):
                return {"problem": pid, "stage": "certificate-audit-error", "whole": "not-graded",
                        "reason": failure}
        if (status == "unknown" and issue not in {"timeout", "resource-limit"} and fixed and not searched
                and not proof_limits.expired()):
            from whole import solver_search
            status, failure = solver_search.search_fixed(
                _proof_result, compiler, work, prefix, source, compiled, budget, counts)
            if failure:
                return {"problem": pid, "stage": "certificate-audit-error", "whole": "not-graded",
                        "reason": failure}
        if status == "unknown" and issue not in {"timeout", "resource-limit"}:
            # Amortize Mathlib loading. Separate namespaces and axiom audits:
            # one independent theorem per seed, never infer a positive result
            # from any number of failed counterexample searches.
            proof_limits.mark_phase("counterexamples")
            numeric = mathlib and not counts.get("fast_search_issue", "").startswith("dependency-unavailable:")
            trial_prefix = ("import Mathlib.Tactic.NormNum\n" if numeric else "") + prefix
            seeds = list(_seeds())[:budget - counts["attempted"]]
            if pid == "P0019" and not issue and seeds and not basis.pilot.has_reference(pid):
                # Some process models cannot be separated on a countable
                # sample space. Only skip probe classes proved equivalent
                # against the actual submitted decision and value graph.
                from whole import stochastic_support29
                partial = stochastic_support29.partial_source(prefix, gold, seeds)
                if partial is not None:
                    branch, names = partial
                    proof_limits.mark_phase("stochastic-support")
                    try:
                        with proof_limits.attempt_window(300):
                            replay = basis.rows.run_lean(compiler, work, ["--stdin"], branch)
                        basis.rows.audit(replay, names)
                    except (ValueError, subprocess.TimeoutExpired):
                        # A different raw type or unsupported shape may
                        # invalidate this particular reduction. Keep search.
                        proof_limits.mark_phase("counterexamples")
                    else:
                        counts["partial_proofs"] = names
                        counts["seeds_covered_by_proof"] = len(seeds)
                        # This is deliberately *not* a whole-graph verdict.
                        counts["inconclusive_reason"] = "positive-drivers-uncountable-sample-unresolved"
                        results[rule] = status
                        attempts[rule] = counts
                        continue
            pending = [seeds[start:start+4] for start in range(0, len(seeds), 4)]
            while pending:
                block = pending.pop(0)
                counts["attempted"] += len(block)
                trials = "".join(_sample_source(pid, gold, defs, unfold, seed, i, numeric=numeric)
                                 for i, seed in enumerate(block))
                status, detail, issue = _proof_result(compiler, work, trial_prefix + trials + "end\n", len(block))
                if issue:
                    if issue.startswith(("dependency-unavailable:", "certificate-audit-error:")):
                        return {"problem": pid, "stage": issue.partition(":")[0], "whole": "not-graded",
                                "reason": issue}
                    if len(block) > 1 and (issue.startswith("proof-search-error:") or issue == "recursion-depth"):
                        # Never trust partial compiler output. Isolate a broken
                        # trial without losing a valid neighbour or new seeds.
                        counts["attempted"] -= len(block)
                        pending[:0] = [[seed] for seed in block]
                        continue
                    counts["last_search_issue"] = issue
                    if issue in {"timeout", "resource-limit"}:
                        break
                    continue
                concrete, admitted, witness = detail
                counts["completed"] += len(block)
                counts["constructible_inputs"] += concrete
                counts["admitted_inputs"] += admitted
                if status == "different":
                    counts["witness_seed"] = dict(zip(("parameter", "input", "raw_plan"), block[witness]))
                    break
        if status == "unknown" and not counts["completed"] and (
                "recovery_issue" in counts or counts.get("fast_search_issue") == "resource-limit"):
            # An unsuccessful compiler process is not an audited unknown.
            failure = counts.get("recovery_issue", counts["fast_search_issue"])
            stage = "certificate-replay-error" if failure.startswith("proof-search-error:") else "referee-resource-limit"
            return {"problem": pid, "stage": stage, "whole": "not-graded", "reason": failure,
                    "additional_counterexamples": {"budget_per_rule": budget, "rules": {**attempts, rule: counts}}}
        if status == "unknown":
            if not counts["completed"]:
                counts["inconclusive_reason"] = "search-interrupted"
            elif not counts["constructible_inputs"]:
                counts["inconclusive_reason"] = "no-typed-input"
            elif not counts["admitted_inputs"]:
                counts["inconclusive_reason"] = "input-admission-unproved"
            else:
                counts["inconclusive_reason"] = "no-separating-proof"
        if score and score.get("business_status")=="equivalent" and status != "equivalent":
            effective[rule] = score["effective_check"]["fixed"]
        elif (status != "equivalent" and module == "WholeReference" and not obstruction.get(rule)
                and decoded.get(rule, {}).get("status") != "equivalent" and not proof_limits.expired()):
            effective[rule] = effective_search.check(
                pid, compiler, work, extensions + prefix, gold, compiled,
                [*defs, *helpers_to_open], status,
                real=bool(mathlib and effective_search.REAL.search(source)))
        results[rule] = status
        attempts[rule] = counts
    outcome = set(results.values())
    whole = (next(iter(outcome)) if len(outcome) == 1 else
             "unknown" if "unknown" in outcome else "convention-dependent")
    certificate = {"equivalent": "universal-whole-equivalence", "different": "refutation-of-whole-equivalence",
                   "unknown": None, "convention-dependent": "conditional-variant-proofs"}
    receipt = {"problem": pid, "stage": "lean", "whole": whole, "certificate": certificate[whole],
               "criterion": "lean-plan-1", "scope": "reference-only",
               "additional_counterexamples": {"budget_per_rule": budget, "rules": attempts}}
    if diagnostics:
        receipt["additional_proofs"] = diagnostics
    if len(rules) > 1:
        receipt["variants"] = results
    if decoded:
        receipt["verified_reformulation"] = decoded
    if obstruction:
        receipt["objective_obstruction"] = obstruction
    receipt["business_status"] = (
        "equivalent" if all(v == "equivalent" or decoded.get(k, {}).get("status") == "equivalent"
                            for k, v in results.items()) else "requires-review")
    effective_search.attach(receipt, effective)
    return receipt


def verify_many(pid, compiled_models, lean, *, cache=None):
    """Evaluate independent, already compiled ASTs for the same public contract."""
    folder = basis.rows.problem_dirs()[pid]
    state = basis.binding(pid, folder)
    with tempfile.TemporaryDirectory(prefix="rco-whole-ast-") as tmp:
        work = Path(tmp)
        proof_limits.mark_phase("graph-modules")
        common = _core(lean, Path(cache) if cache is not None else work / "core")
        for file in CORE:
            shutil.copyfile(common / file.with_suffix(".olean").name, work / file.with_suffix(".olean").name)
        proof_limits.mark_phase("reference")
        interface = _prepare(pid, folder, lean, work, state)
        needs_mathlib = any(m.get("imports") for m in compiled_models) or any(
            "import Mathlib" in f.read_text(encoding="utf8") for f in work.glob("*.lean"))
        compiler = basis.with_mathlib(lean) if needs_mathlib else lean
        return [_one(pid, work, compiler, interface, model) for model in compiled_models]


def verify(pid, compiled, lean, *, cache=None):
    return verify_many(pid, [compiled], lean, cache=cache)[0]
