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

from whole import basis
from evaluation.counterexample_budget import get_budget

CORE = (basis.LEAN / "lean_equivalence/ModelJudge.lean", basis.LEAN / "Reformulation.lean",
        basis.LEAN / "evaluation/Pilot.lean")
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


def _model(compiled):
    sense = compiled.get("sense_term") or "." + compiled["sense"]
    return f"""def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => {compiled['raw_type']}
  accepts := fun d => {compiled['accepts']}
  feasible := fun d x => {compiled['feasible']}
  observe := fun d x => {compiled['observe']}
  value := fun d x => {compiled['value']}
  sense := {sense}
"""


def _transfer(defs, maps):
    close = (f"first | assumption | rfl | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ "
             f"| exact hx.1 | exact hx.2 | solve | simpa only [{defs}] using hx "
             f"| simp only [{defs}] at hx ⊢ <;> first | assumption | rfl | exact hx.1 | exact hx.2")
    return "      first\n" + "".join(
        f"      | refine ⟨{lift}, ?_, ?_, ?_⟩ <;> ({close})\n" for lift in maps)


def _outcome_probe(pid, defs, extra, left, right, which, points=None):
    # Negate attainment on the opposing model, excluding *every* private lift.
    pilot = basis.pilot.has_reference(pid)
    parameter = "exact Probe.p" if pilot else _point(pid, 2, 1)
    data = "exact Probe.d" if pilot else _point("", 2)
    decision = "first | exact Probe.x | " + _point("", 2) if pilot else _point("", 2)
    if points is not None:
        parameter, data, decision = points
    return f"""  | apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : ({left} p).Raw d)
      (hi : ({left} p).accepts d) (hx : ({left} p).feasible d x)
      (hn : ¬ ModelJudge.Attains ({right} p) d (({left} p).observe d x) (({left} p).value d x)) =>
      (ModelJudge.Difference.{which} d x hi hx hn).refutes (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · {parameter}
    · {data}
    · {decision}
    · solve | trivial | decide | simp [{defs}{extra}]
    · solve | trivial | decide | simp [{defs}{extra}]
    · rintro ⟨_, y, hy, hplan, hv⟩
      dsimp only [{defs}] at hplan hv
      try subst y
      solve | contradiction | simp [{defs}{extra}] at hv hy
"""


def _find(pid, gold, extra_defs, unfold=()):
    # Definitional equality can delta-reduce through imported definitions. simp
    # additionally handles e.g. different groupings of conjunctions and auxiliaries.
    defs = ", ".join(["gold", "submitted", *extra_defs, "and_assoc", "and_left_comm", "and_comm"])
    pilot = basis.pilot.has_reference(pid)
    point = "exact Probe.p" if pilot else _point(pid, 2)
    input_point = "exact Probe.d" if pilot else _point("", 1)
    direction_cases = ""
    if pid == "P0448":
        for primal in ("false", "true"):
            direction_cases += f"""  | apply Pilot.Finding.different
    intro h
    let p : GParam := ⟨0, 0, 0, fun _ => 0, {primal}⟩
    have clash := (h p).1
    solve | cases clash
"""
    forward = _transfer(defs, ("x", "(x, 0)", "(x, ())", "(x, false)", "(x, default)", "x.1", "x.2"))
    backward = _transfer(defs, ("x", "x.1", "x.2", "(x, 0)", "(x, ())", "(x, false)", "(x, default)"))
    extra = "".join(", " + name for name in unfold)
    outcomes = (_outcome_probe(pid, defs, extra, "gold", "submitted", "refOnly")
                + _outcome_probe(pid, defs, extra, "submitted", "gold", "candOnly"))
    return f"""def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}
def finding : Pilot.Finding (∀ p, ModelJudge.Equivalent (gold p) (submitted p)) := by
  first
  | apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · {point}
{direction_cases}  | apply Pilot.Finding.equivalent
    intro p
    apply ModelJudge.equivalentOfTransfers
    · rfl
    · intro d
      solve | rfl | simp only [{defs}]
    · intro d hd x hx
{forward}    · intro d hd x hx
{backward}  | apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_, ?_⟩
    · intro d
      solve | rfl | simp only [{defs}]
    · intro d y v
      solve | rfl | simp only [ModelJudge.Attains, {defs}, exists_prop, exists_and_left]
  | apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (bad : ¬ ((gold p).accepts d ↔ (submitted p).accepts d)) =>
      bad ((h p).2.1 d)) ?_ ?_ ?_
    · {point}
    · {input_point}
    · intro dom
      solve | contradiction | simp [{defs}{extra}] at dom
{outcomes}  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _seed_term(number):
    # Prefer the requested scalar even underneath functions and products.
    # Dependent structures with impossible side conditions simply fail this trial.
    boolean = "true" if number % 2 else "false"
    atom = f"first | exact ({number}) | exact {boolean} | exact () | exact Pilot.integers | exact Int"
    scalar = f"{atom} | infer_instance | exact default"
    level = scalar
    for _ in range(2):
        level = (atom + f" | (intros; solve | exact ({number}) | exact {boolean})"
                 + f" | (solve | constructor <;> ({level})) | infer_instance | exact default")
    return level


def _sample_source(pid, gold, defs, unfold, seed):
    param, data, decision = map(_seed_term, seed)
    if pid == "P0498":
        param = _point(pid, 2)
    if basis.pilot.has_reference(pid):
        param += " | exact Probe.p"
    points = (param, data, decision)
    simp = ", ".join(["gold", "submitted", *defs])
    extra = "".join(", " + n for n in unfold)
    left = _outcome_probe(pid, simp, extra, "gold", "submitted", "refOnly", points)
    right = _outcome_probe(pid, simp, extra, "submitted", "gold", "candOnly", points)
    return f"""def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}
def sampleInput : Option (Sigma GInput) := by
  first
  | refine some ⟨?_, ?_⟩
    · {param}
    · {data}
  | exact none
def finding : Pilot.Finding (∀ p, ModelJudge.Equivalent (gold p) (submitted p)) := by
  first
  | apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (bad : (gold p).sense ≠ (submitted p).sense) => bad (h p).1) ?_ ?_
    · {param}
    · intro clash
      solve | cases clash
  | apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (bad : ¬ ((gold p).accepts d ↔ (submitted p).accepts d)) =>
      bad ((h p).2.1 d)) ?_ ?_ ?_
    · {param}
    · {data}
    · intro dom
      solve | contradiction | simp [{simp}{extra}] at dom
{left}{right}  | exact .unknown
end
#print axioms finding
#reduce finding.status
#reduce sampleInput.isSome
"""


def _seeds():
    for data, raw in ((0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (-1, 1), (1, -1), (2, 2)):
        for parameter in (1, 2, 0, 3):
            yield parameter, data, raw


_RESOURCE = re.compile(r"out of memory|memory limit|stack overflow|deep recursion|maximum recursion depth|"
                       r"maximum (?:number of )?heartbeats|deterministic.*timeout|maximum memory|"
                       r"Lean exited with (?:-1073741571|3221225725|137|-9)\b", re.I)


def _proof_result(compiler, work, source, sample=False):
    try:
        output = basis.rows.run_lean(compiler, work, ["--stdin"], source)
    except subprocess.TimeoutExpired:
        return "unknown", None, "timeout"
    except ValueError as error:
        # The submission has already typechecked. A broken probe is never evidence
        # against it, even if Lean's recovery printed a status using sorryAx.
        reason = str(error)
        if _RESOURCE.search(reason):
            return "unknown", None, "resource-limit"
        if re.search(r"unknown (?:module prefix|package)|object file .* does not exist|"
                     r"no such file or directory|cannot find (?:module|file)", reason, re.I):
            return "unknown", None, "dependency-unavailable: " + reason[:600]
        return "unknown", None, "proof-search-error: " + reason[:600]
    try:
        basis.rows.audit(output, ["finding"])
        states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", output)
        if len(states) != 1:
            raise ValueError("missing or ambiguous kernel verdict")
        concrete = None
        if sample:
            flags = re.findall(r"(?m)^(true|false)\s*$", output)
            if len(flags) != 1:
                raise ValueError("missing or ambiguous sample construction flag")
            concrete = flags[0] == "true"
        return states[0], concrete, None
    except ValueError as error:
        return "unknown", None, "certificate-audit-error: " + str(error)[:600]


def _one(pid, work, compiler, interface, compiled):
    module, param, inp, plan, val, rules = interface
    imports = compiled.get("imports", ())
    header = "\n".join("import " + m for m in dict.fromkeys([module, "Pilot", "Reformulation", *imports]))
    # Scope selection follows the referee compiler's trusted operation registry.
    options = OPTIONS
    if isinstance(compiler, basis.rows.LeanWithImports):
        options = ("set_option linter.unnecessarySeqFocus false\n"
                   "set_option linter.unreachableTactic false\n") + options
    header += "\n" + options
    if any(m.startswith("Mathlib.Algebra.BigOperators") for m in imports):
        header += "open scoped BigOperators\n"
    header += (f"abbrev GParam := {param}\nabbrev GInput := {inp}\nabbrev GPlan := {plan}\n"
               f"abbrev GValue (p : GParam) := {val}\n")
    # Dependency/setup errors belong to the judge, even if a submission happens
    # to use an operation requiring that package. Check the interface first.
    support = header + "end\n"
    support_file = work / "InputContract.lean"
    if not support_file.exists() or support_file.read_text(encoding="utf8") != support:
        support_file.write_text(support, encoding="utf8")
        basis.rows.run_lean(compiler, work, ["-o", "InputContract.olean", support_file.name])
    source = "import InputContract\n" + options
    if any(m.startswith("Mathlib.Algebra.BigOperators") for m in imports):
        source += "open scoped BigOperators\n"
    source += _model(compiled) + "end\n"
    (work / "Submission.lean").write_text(source, encoding="utf8")
    try:
        basis.rows.run_lean(compiler, work, ["-o", "Submission.olean", "Submission.lean"])
    except ValueError as error:
        # The contestant controls the terms, not the referee or its imports.
        if _RESOURCE.search(str(error)) or str(error).startswith("Lean exited with "):
            return {"problem": pid, "stage": "referee-resource-limit", "whole": "not-graded",
                    "reason": str(error)[:1000]}
        return {"problem": pid, "stage": "validation", "whole": "invalid-submission", "reason": str(error)}
    defs = {"WholeReference": ["WholeReference.model"], "Reference": ["Contract.asModel", "Reference.model"],
            "AllocationVariants": ["AllocationVariants.model"]}[module]
    results = {}
    unfold = ["Probe.d", "Probe.x", "Probe.p", "Pilot.sum", "Pilot.binary"] if module == "Reference" else []
    if module == "WholeReference":
        source = (work / "WholeReference.lean").read_text(encoding="utf8")
        unfold = ["WholeReference." + n for n in ("legal", "rows", "next", "accepts", "feasible")
                  if re.search(r"^def " + n + r"\s", source, re.M)]
    budget = get_budget()
    attempts = {}
    for rule, gold in rules.items():
        probe_import = "import Probe\n" if module == "Reference" else ""
        prefix = "import Submission\n" + probe_import + options
        status, _, issue = _proof_result(compiler, work, prefix + _find(pid, gold, defs, unfold))
        if issue and issue.startswith(("dependency-unavailable:", "certificate-audit-error:")):
            return {"problem": pid, "stage": issue.partition(":")[0], "whole": "not-graded", "reason": issue}
        counts = {"attempted": 0, "completed": 0, "constructible_inputs": 0}
        if issue:
            counts["fast_search_issue"] = issue
        if status == "unknown" and issue not in {"timeout", "resource-limit"}:
            for seed in _seeds():
                if counts["attempted"] >= budget:
                    break
                counts["attempted"] += 1
                source = prefix + _sample_source(pid, gold, defs, unfold, seed)
                status, concrete, issue = _proof_result(compiler, work, source, sample=True)
                if issue:
                    if issue.startswith(("dependency-unavailable:", "certificate-audit-error:")):
                        return {"problem": pid, "stage": issue.partition(":")[0], "whole": "not-graded",
                                "reason": issue}
                    counts["last_search_issue"] = issue
                    if issue in {"timeout", "resource-limit"}:
                        break
                    continue
                counts["completed"] += 1
                counts["constructible_inputs"] += int(concrete)
                if status == "different":
                    counts["witness_seed"] = dict(zip(("parameter", "input", "raw_plan"), seed))
                    break
        results[rule] = status
        attempts[rule] = counts
    outcome = set(results.values())
    whole = (next(iter(outcome)) if len(outcome) == 1 else
             "unknown" if "unknown" in outcome else "convention-dependent")
    certificate = {"equivalent": "universal-whole-equivalence", "different": "refutation-of-whole-equivalence",
                   "unknown": None, "convention-dependent": "conditional-variant-proofs"}
    receipt = {"problem": pid, "stage": "lean", "whole": whole, "certificate": certificate[whole],
               "additional_counterexamples": {"budget_per_rule": budget, "rules": attempts}}
    if len(rules) > 1:
        receipt["variants"] = results
    return receipt


def verify_many(pid, compiled_models, lean, *, cache=None):
    """Evaluate independent, already compiled ASTs for the same public contract."""
    folder = basis.rows.problem_dirs()[pid]
    state = basis.binding(pid, folder)
    with tempfile.TemporaryDirectory(prefix="rco-whole-ast-") as tmp:
        work = Path(tmp)
        common = _core(lean, Path(cache) if cache is not None else work / "core")
        for file in CORE:
            shutil.copyfile(common / file.with_suffix(".olean").name, work / file.with_suffix(".olean").name)
        interface = _prepare(pid, folder, lean, work, state)
        needs_mathlib = any(m.get("imports") for m in compiled_models) or any(
            "import Mathlib" in f.read_text(encoding="utf8") for f in work.glob("*.lean"))
        compiler = basis.with_mathlib(lean) if needs_mathlib else lean
        return [_one(pid, work, compiler, interface, model) for model in compiled_models]


def verify(pid, compiled, lean, *, cache=None):
    return verify_many(pid, [compiled], lean, cache=cache)[0]
