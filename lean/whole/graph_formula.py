"""Proof-only whole-plan comparison for registered formula-meaning-1 submissions.

No user-supplied input predicate is a hypothesis or an obligation. The one
admission hypothesis in PlanGraph.Equivalent comes from the pinned reference.
"""
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory

import proof_limits
from . import basis, submit, submit_proofs as proofs, submit_domains as arithmetic

judge = submit.judge
CLAIM = "PlanGraph.Equivalent"

_COMMON = r"""
set_option autoImplicit false
set_option linter.unusedVariables false
open Pilot ModelJudge
namespace GraphFormula
variable {I B V : Type}
-- This lemma changes only the coordinates of the pinned reference. It
-- transports both polarities without assuming any submitted input predicate.
theorem coordinates {r s t : Model I B V} (h : ModelJudge.Equivalent r s) :
    PlanGraph.Equivalent r t ↔ PlanGraph.Equivalent s t := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.symm.trans hs, ?_⟩
    intro d hd plan value
    have hr := (h.2.1 d).mpr hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hr,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hd,z⟩).2⟩
    exact hq.symm.trans (hg d hr plan value)
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.trans hs, ?_⟩
    intro d hd plan value
    have hs' := (h.2.1 d).mp hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hd,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hs',z⟩).2⟩
    exact hq.trans (hg d hs' plan value)
end GraphFormula
open GraphFormula
"""

_SAME = r"""
private theorem samePlan (p : Parameter)
    (hs : (goldModel p).sense = (userModel p).sense)
    (hf : ∀ d x, (goldModel p).accepts d →
      ((goldModel p).feasible d x ↔ (userModel p).feasible d x))
    (hv : ∀ d x, (goldModel p).accepts d → (goldModel p).feasible d x →
      (goldModel p).value d x = (userModel p).value d x) :
    PlanGraph.Equivalent (goldModel p) (userModel p) := by
  refine ⟨hs, ?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x,hx,hp,hv'⟩
    exact ⟨x,(hf d x hd).mp hx,hp,(hv d x hd hx).symm.trans hv'⟩
  · rintro ⟨x,hx,hp,hv'⟩
    have hx' := (hf d x hd).mpr hx
    exact ⟨x,hx',hp,(hv d x hd hx').trans hv'⟩
"""

def _result(base, status, stage="lean", **extra):
    score = {"equivalent":"correct", "different":"not-passed", "unknown":"unknown"}[status]
    reform = dict(criterion=CLAIM, whole=status, input_policy="reference-only",
                  certified_obligations=(["sense", "forward", "backward"] if status == "equivalent" else []))
    return dict(base, stage=stage, whole=status, strict_result=score,
                lean={"reformulation":reform}, **extra)


class _CertificateError(Exception):
    pass


def _check(lean, work, text, base):
    try:
        return _replay(lean, work, text, base)
    except ValueError as exc:
        raise _CertificateError(str(exc)) from exc


def _replay(lean, work, text, base):
    proof_limits.mark_phase("graph-modules")
    graph = Path(__file__).with_name("PlanGraph.lean")
    basis.compile_module(lean, work, graph)
    transfer = graph.with_name("GraphTransfer.lean")
    basis.compile_module(lean, work, transfer)
    base["transfer_sha256"] = sha256(transfer.read_bytes()).hexdigest()
    base["criterion_sha256"] = sha256(graph.read_bytes()).hexdigest()
    src = "import PlanGraph\nimport GraphTransfer\n" + text + "\n#print axioms whole\n#reduce whole.status\n"
    proof_limits.mark_phase("formula-graph-proof")
    output = basis.rows.run_lean(lean, work, ["--stdin"], src)
    proof_limits.mark_phase("certificate-audit")
    basis.rows.audit(output, ["whole"])
    statuses = [s.removeprefix("Pilot.").removeprefix("Status.") for s in output.splitlines()
                if s.startswith(("Status.", "Pilot.Status."))]
    if len(statuses) != 1 or statuses[0] not in ("equivalent", "different", "unknown"):
        raise ValueError("Missing or ambiguous Lean graph verdict")
    base["judge_sha256"] = sha256(src.encode()).hexdigest()
    base["judge_log_sha256"] = sha256(output.encode()).hexdigest()
    return statuses[0]



def _pilot_probes(pid, unfold):
    """Disprove graph inclusion, never by failure of one auxiliary assignment."""
    helpers = judge.grade.model_counterexamples
    roles = list(judge.alignment.ROLES[pid].values())
    fields = {r.field:r for r in roles}
    declarations, branches = [], []
    points = [("Probe.d","Probe.x")]
    if pid in ("P0432", "P0411", "P0427"):
        return "", ""
    if pid == "P0029":
        points.append(("Probe.d", "Probe.assignedClosed"))
    for n in range(2, min(3,submit.get_budget())+1):
        entry = helpers.point(roles,n)
        d, x = f"graphData{n}", f"graphPlan{n}"
        declarations.extend([helpers.definition(d,"Data","Probe.d",entry["input_overrides"],fields),
                             helpers.definition(x,"Decision","Probe.x",entry["decision_overrides"],fields)])
        points.append((d,x))
    if pid == "P0433":
        # Two distinct selected routes covering the same customer separate
        # exact service from mere coverage, even when both agree at one route.
        declarations += ["private abbrev two : Parameter := ⟨integers, 1, 2⟩",
                         "private def twins : Data two := ⟨fun _ _ => 1, fun _ => 1⟩",
                         "private def both : Decision two := ⟨fun _ => 1⟩"]
        conclude = f"simp only [{unfold}, two, twins, both, Pilot.binary] <;> decide"
        branches += ["  | ortopia_try 450000 =>", "    apply Finding.different", "    intro h",
                     "    refine PlanGraph.candOnly (a := goldModel two) (b := userModel two) twins both ?_ ?_ ?_ (h two)",
                     f"    · solve | {conclude}", f"    · solve | {conclude}",
                     "    · rintro ⟨y, hy, hp, _⟩",
                     "      have same : y = both := congrArg Decision.mk hp",
                     "      subst y", f"      revert hy; {conclude}"]
    for d,x in points:
        defs = f"{unfold}, {d}, {x}, Probe.d, Probe.x, Probe.p, Pilot.binary"
        simple = f"simp only [{defs}] <;> decide"
        for way in ("PlanGraph.refOnly", "PlanGraph.candOnly"):
            steps = ["  | ortopia_try 450000 =>", "    apply Finding.different", "    intro h",
                     f"    refine {way} (a := goldModel Probe.p) (b := userModel Probe.p) {d} {x} ?_ ?_ ?_ (h Probe.p)",
                     f"    · solve | {simple}", f"    · solve | {simple}",
                     "    · rintro ⟨y, hy, hp, hv⟩"]
            if pid in ("P0198","P0433","P0046"):
                rebuild = "Decision.mk" if pid!="P0046" else "(fun u => Decision.mk u.1 u.2)"
                steps += [f"      have same : y = {x} := congrArg {rebuild} hp", "      subst y",
                          f"      revert hy hv; {simple}"]
            else:
                # Preserve every private variable in y. Only the two shared
                # business coordinates may be rewritten using observation equality.
                steps += [f"      simp only [{defs}] at hp",
                          "      obtain ⟨h1,h2⟩ := Prod.mk.inj hp",
                          "      first",
                          f"      | solve | revert hv; simp only [{defs}, h1,h2] <;> decide",
                          f"      | solve | revert hy; simp only [{defs}, h1,h2,and_imp]; intros; contradiction"]
            branches += steps
    return "\n".join(declarations) + "\n", "\n".join(branches) + "\n"

def _pilot_text(pid, aligned):
    extra = ", Submission.model, Align.toSubmittedData, Align.toSubmittedDecision" if aligned else ""
    unfold = f"goldModel, userModel, asModel, Reference.model, Candidate.model{extra}, ModelAST.eval"
    laws = {"P0099":", p.subLeZero, p.zeroLeSub", "P0411":", Contract.sum_mask_swap p"}.get(pid, "")
    defs = unfold + laws + ", and_true, true_and, and_self"
    lint = "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n" if pid == "P0411" else ""
    text = "import Candidate\nimport Probe\n" + lint + _COMMON + """
open Contract
private abbrev goldModel (p : Parameter) := asModel p (Reference.model p)
private abbrev userModel (p : Parameter) := asModel p (Candidate.model p)
""" + _SAME
    text += f"""
def whole : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h Probe.p).1
    contradiction
  | ortopia_try 1000000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      first
      | rfl
      | ortopia_try 150000 => (constructor <;> intro h <;> ortopia_from h)
      | solve
        | simp only [{defs}] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
      | ortopia_try 150000 =>
        simp only [{defs}]
        constructor <;> intro h <;> ortopia_from h
      | ortopia_try 12000 => (simp [{defs}, and_assoc, and_comm, and_left_comm])
    · intro d x hd hx
      first
      | rfl
      | solve | simp [{defs}]
      | simp only [{defs}] at hd hx ⊢
        revert hd hx
        simp only [and_imp]
        intros
        simp_all
"""
    cheap = f"simp only [{unfold}, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide"
    if pid in ("P0029", "P0433"):
        text += f"""  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.x ?_ ?_ ?_ (h Probe.p)
    · solve | {cheap}
    · solve | {cheap}
    · intro z
      exact Probe.absent _ ⟨by {cheap}, z⟩
"""
    if pid == "P0432":
        text += f"""  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.x Probe.valid ?_ ?_ (h Probe.p)
    · solve | {cheap}
    · rintro ⟨y,hy,hp,hv⟩
      have integr : (Reference.model Probe.p).integrality Probe.d y := by
        revert hy
        simp only [{unfold}, and_true, true_and, and_self, and_imp]
        intros
        repeat' (first | assumption | apply And.intro)
      rcases Probe.lifts y hp (integr.2.1 0) (integr.2.2 0) with e | e | e | e
      all_goals subst y; revert hv hy
      all_goals simp only [{unfold}, Probe.d, Probe.x, Probe.lift, Pilot.binary] <;> decide
"""
    if pid == "P0411":
        text += f"""  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    obtain ⟨y,hy,hp,hv⟩ := ((h Probe.p).2 Probe.d Probe.fullAttains.1 _ _).mp Probe.fullAttains.2
    have ey : y = Probe.full := Probe.eq_of_plan y hp
    subst y
    first
    | solve | simp [{unfold}, Probe.p, Probe.d, Probe.full, Pilot.sum, Fin.forall_fin_one] at hy hv
    | revert hy
      simp only [{unfold}, true_and, and_true, and_imp]
      intros
      exact Int.lt_irrefl 1 ((‹∀ _ : Fin 1, (1 : Int) < 1›) 0)
"""
    declarations, branches = _pilot_probes(pid, unfold)
    return text.replace("def whole :", declarations + "def whole :") + branches + "  | exact .unknown\n"


def _pilot(pid, doc, base, lean):
    proof_limits.mark_phase("pilot-setup")
    fields, expr = judge.align(pid, doc, base["mapping"], whole_only=True)
    rows = doc["formulas"]
    aggregate = {field: ["true"] for field in judge.grade.ROWS[pid]}
    aggregate.update(accepts=["true"],
                     extra=judge.conjunction([expr[r["id"]] for r in rows if r["kind"] == "constraint"]),
                     objective=next(expr[r["id"]] for r in rows if r["kind"] == "objective"))
    model = dict(format="rco-ast-1", problem=pid, sense=doc["sense"], fields=fields, formulas=aggregate)
    data = json.dumps(model, ensure_ascii=False, separators=(",", ":")).encode()
    base["normalized_sha256"] = sha256(data).hexdigest()
    base["reference_digests"] = judge.grade.reference_pins(pid)
    def inspect(compiler, work):
        return _check(compiler, work, _pilot_text(pid, (work/"Submitted.lean").is_file()), base)
    with TemporaryDirectory(prefix="graph-pilot-") as tmp:
        path = Path(tmp) / "candidate.json"
        path.write_bytes(data)
        return judge.grade.grade(pid, path, lean, whole_only=True, inspect_build=inspect)

def _guard(n, guard, profile, rows):
    # Definedness of division/sqrt in a business expression is separate
    # from the ignored input prechecks. In particular, a submitted guard
    # cannot justify a division that is undefined on reference data.
    key = guard.kind
    assert key in ("constraint", "objective")
    goal = guard.operand + " ≠ 0" if guard.operation == "div" else "0 ≤ " + guard.operand
    for name, typ, isindex in reversed(guard.scope):
        goal = f"∀ ({name} : {typ}), " + goal if isindex else f"({typ}) → " + goal
    scope = "(gradingModel p).accepts d → "
    args = ["p", "d", "x", "accepted"]
    if key == "objective":
        scope += "actual_constraint p d x → "
        args.append("feasible")
    args.extend(name for name, _, _ in guard.scope)
    src = [f"def guard{n} : Finding (∀ {proofs.PDX}, {scope}{goal}) := by",
           "  classical", "  first",
           "  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]",
           "  | apply Finding.equivalent", "    intro " + " ".join(args)]
    facts = []
    def expand(predicate, names, prefix, defs):
        unfolded = ", ".join([*defs, *names, *profile.unfold])
        if unfolded:
            src.append(f"    try simp only [{unfolded}] at {predicate}")
        ids = [prefix + str(i) for i in range(len(names))]
        if len(ids) > 1:
            src.append(f"    rcases {predicate} with ⟨" + ", ".join(ids) + "⟩")
        elif ids:
            src.append(f"    have {ids[0]} := {predicate}")
        facts.extend(ids)
    src.append("    rw [cover_input p d] at accepted")
    expand("accepted", [f"gold{i}" for i,r in enumerate(profile.rows.values()) if r[0]=="input"],"a",[])
    if key == "objective":
        expand("feasible", [f"sub{i}" for i,r in enumerate(rows) if r["kind"]=="constraint"],"s",["actual_constraint"])
    src.extend("    " + s for s in arithmetic.discharge(guard, facts))
    src.append("  | exact .unknown")
    return "\n".join(src)


def _native_text(profile, rows):
    src = ["""import Predicates
open WholeReference
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section""", _COMMON, """
private abbrev goldModel := gradingModel
private abbrev userModel := submitted

private theorem graphIndicator01 (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1) := by
  by_cases h : P <;> simp [h]
""", _SAME, """
def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first"""]
    if profile.witnesses:
        p = profile.witnesses[0][0]
        src.extend(["  | ortopia_try 50000 =>", "    apply Finding.different", "    intro h",
                    f"    have bad := (h ({p})).1", "    contradiction"])
    src.extend(["  | ortopia_try 2000000 =>", "    apply Finding.equivalent",
                "    intro p", "    apply samePlan", "    · rfl"])
    tags = list(profile.rows.values())
    gold_defs = [f"gold{i}" for i in range(len(tags))]
    sub_defs = [f"sub{i}" for i in range(len(rows))]
    for key in ("constraint", "objective"):
        isobj = key == "objective"
        eq = "=" if isobj else "↔"
        args = "d x hd hx" if isobj else "d x hd"
        names = [f"actual_{key}", *[f"sub{i}" for i,r in enumerate(rows) if r["kind"]==key],
                 *[f"gold{i}" for i,r in enumerate(tags) if r[0]==key]]
        laws = ["and_self", "true_and", "and_true"]
        shared = ", ".join([*names, *laws])
        expanded = ", ".join([*names, *profile.unfold, *laws, *profile.row_simp])
        src.extend([f"    · intro {args}", f"      change _ {eq} actual_{key} p d x",
                    f"      rw [cover_{key} p d x]", "      all_goals first",
                    "        | rfl"])
        transfer = "constructor <;> intro h <;> ortopia_from h"
        if not isobj:
            src.append(f"        | ortopia_try 180000 => ({transfer})")
        # Normalize arithmetic inside each predicate, never AC-sort the
        # conjunction of all constraints. Each direction requires a proof.
        algebra = "sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul"
        normalized = f"{shared}, graphIndicator01, ge_iff_le, {algebra}"
        finish = "ring" if isobj else transfer
        src += [f"        | ortopia_try 80000 => (simp only [{shared}])",
                f"        | ortopia_try 450000 => (simp only [{normalized}] <;> ({finish}))",
                f"        | ortopia_try 200000 => (simp only [{expanded}] <;> ({finish}))",
                f"        | ortopia_try 200000 => (norm_num [{expanded}])"]
        if not isobj:
            src.append(f"        | ortopia_try 12000 => (simp only [{shared}, and_assoc, and_comm, and_left_comm])")
        scoped = ", ".join([*gold_defs, *sub_defs, "actual_constraint", "actual_objective",
                            *profile.unfold, "and_true", "true_and", "and_self"])
        src += ["        | change (gradingModel p).accepts d at hd",
                "          rw [cover_input p d] at hd"]
        if isobj:
            src += ["          change (gradingModel p).feasible d x at hx",
                    "          rw [cover_constraint p d x] at hx",
                    f"          simp only [{scoped}] at hd hx ⊢",
                    "          revert hd hx", "          simp only [and_imp]", "          intros",
                    "          first | solve | simp_all | solve | linarith"]
        else:
            src += [f"          simp only [{scoped}] at hd ⊢",
                    "          constructor <;> revert hd <;> simp only [and_imp] <;> intros",
                    "          all_goals repeat' (first | assumption | apply And.intro)"]
    finite = (*(proofs.FINITE if profile.expand_witness_axes else ()), *profile.row_simp)
    witness = profile.witness_simp or ("gradingModel", *profile.unfold)
    if profile.witness_simp:
        witness = ("cover_input","cover_constraint","cover_objective",*gold_defs,*witness)
    defs = ", ".join(["goldModel","userModel","submitted","actual_constraint","actual_objective",
                      *sub_defs,*witness,*finite])
    norms = ", ".join(finite)
    compare = profile.compare_observation
    for point in profile.witnesses:
        p,d,x = [f"({term})" for term in point]
        for lemma in ("PlanGraph.refOnly", "PlanGraph.candOnly"):
            src += ["  | ortopia_try 450000 =>", "    apply Finding.different", "    intro h",
                    f"    refine {lemma} (a := goldModel {p}) (b := userModel {p}) {d} {x} ?_ ?_ ?_ (h {p})",
                    f"    · solve | simp only [{defs}] <;> norm_num [{norms}]",
                    f"    · solve | simp only [{defs}] <;> norm_num [{norms}]",
                    "    · rintro ⟨y,hy,hp,hv⟩",
                    "      " + (compare.replace("WITNESS", x) if compare else f"try (change y = {x} at hp; subst y)"),
                    "      first",
                    f"      | solve | simp only [{defs}] at hv <;> norm_num [{norms}] at hv",
                    f"      | solve | simp only [{defs}] at hy <;> norm_num [{norms}] at hy",
                    # For a projected plan, feasibility or value alone may be
                    # attainable. Exclude their conjunction for every lift.
                    "      | ortopia_try 180000 =>",
                    f"        simp only [{defs}] at hy hv",
                    f"        norm_num [{norms}] at hy hv",
                    "        revert hy",
                    "        simp only [and_imp]",
                    "        intros",
                    "        linarith",
                    f"      | simp only [{defs}] at hy",
                    f"        norm_num [{norms}] at hy",
                    "        repeat' (have pieces : _ ∧ _ := hy; clear hy; obtain ⟨item,hy⟩ := pieces)",
                    "        linarith"]
    src += ["  | exact .unknown", "def whole : Finding (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :="]
    if profile.coordinate_certificate:
        bridge = profile.coordinate_certificate
        src += ["  match onCoordinates with",
                f"  | .equivalent h => .equivalent (fun p => (coordinates ({bridge} p).equivalent).mpr (h p))",
                f"  | .different h => .different (fun k => h (fun p => (coordinates ({bridge} p).equivalent).mp (k p)))",
                "  | .unknown => .unknown"]
    else:
        src += ["  onCoordinates"]
    return "\n".join(src)

def _native(pid, doc, base, lean):
    profile = submit.PROFILES[pid]
    declarations = submit.preflight_native(doc)
    rows = [r for r in doc["formulas"] if r["kind"] != "input"]
    doc = dict(doc, formulas=rows)
    trace = base["mapping"]
    mapping, declared = submit.align(profile, pid, doc, declarations, trace)
    def render(node, env, depth=0):
        return submit.expression(node, profile, mapping, declared, trace["axes"], env, input_only=False, depth=depth)
    def bind(args, env, depth):
        return submit.bound_scope(args, profile, trace["axes"], env, depth)
    terms = [render(r["expr"], {}) for r in rows]
    guards = [guard for i,r in enumerate(rows)
              for guard in arithmetic.collect(i,r["kind"],r["expr"],render,bind)]
    folder = basis.rows.problem_dirs()[pid]
    if basis.binding(pid, folder) != "paper-reference":
        raise RuntimeError("Pinned whole model unavailable")
    base["reference_digests"] = json.loads((folder / "lean/WholeReference.lock.json").read_bytes())
    budget = submit.get_budget()
    bank = profile.witnesses
    profile = replace(profile, witnesses=bank[:budget])
    base["counterexample_search"] = dict(budget=budget, available_points=len(bank), selected_points=len(profile.witnesses))
    with TemporaryDirectory(prefix="graph-native-") as tmp:
        work = Path(tmp)
        if "version 4.8.0," not in basis.rows.run_lean(lean, work, ["--version"]):
            raise RuntimeError("Lean 4.8.0 required")
        for file in ["lean_equivalence/ModelJudge.lean", "Reformulation.lean", "evaluation/Pilot.lean"]:
            basis.compile_module(lean, work, basis.LEAN / file)
        proof_limits.mark_phase("reference")
        compiler = basis.native_runner(pid, lean, folder, work)
        proof_limits.mark_phase("predicates")
        source = proofs.build_predicates(profile, doc, terms)
        base["normalized_sha256"] = sha256(source.encode()).hexdigest()
        proofs.module(compiler, work, "Predicates", source)
        names = ["cover_input", "cover_constraint", "cover_objective",
                 *(f"embedding{i}" for i,s in enumerate(profile.symbols.values()) if s[3].startswith("embedding:"))]
        stamps = "import Predicates\n" + "\n".join("#print axioms " + n for n in names)
        basis.rows.audit(basis.rows.run_lean(compiler, work, ["--stdin"], stamps), names)
        proof_limits.mark_phase("arithmetic-domain")
        for start in range(0, len(guards), 12):
            block = guards[start:start+12]
            module = "GraphArithmetic" + str(start)
            src = ["import Predicates", "open WholeReference Pilot ModelJudge", "open scoped BigOperators",
                   "set_option linter.unreachableTactic false", "set_option linter.unusedVariables false", "noncomputable section"]
            src.extend(_guard(i, g, profile, rows) for i,g in enumerate(block,start))
            proofs.module(compiler, work, module, "\n".join(src))
            states = proofs.findings(compiler, work, [module], [f"guard{i}" for i in range(start,start+len(block))])
            if any(status != "equivalent" for status in states.values()):
                base["arithmetic_domain"] = {"status":"unknown"}
                return "unknown"
        base["arithmetic_domain"] = {"status":"proved", "checks":len(guards)}
        return _check(compiler, work, _native_text(profile, rows), base)


def evaluate(pid, raw, lean):
    """Keep compatibility callers inside the same deadline as the public CLI."""
    with proof_limits.proof_window():
        result = _evaluate(pid, raw, lean)
        if proof_limits.expired() or result.get("stage") == "referee-timeout":
            result = dict(problem=pid, stage="referee-timeout", whole="not-graded",
                          timeout_phase=proof_limits.current_phase(),
                          strict_result="not-graded", reason="Lean 证明搜索超时。")
        return dict(result, criterion="lean-plan-1", scope="reference-only",
                    proof_timeout_seconds=proof_limits.PROOF_SECONDS)


def _evaluate(pid, raw, lean):
    """Compare a registered AST, returning unknown whenever no graph proof is available."""
    base = dict(problem=pid, mode="whole-only", submission_sha256=sha256(raw).hexdigest(),
                mapping={"axes":{}, "symbols":{}})
    if pid not in judge.grade.ROWS and pid not in submit.PROFILES:
        return _result(base, "unknown", "unsupported", reason="本题尚无可用的 formula-meaning-1 坐标映射。")
    try:
        doc = judge.unpack(raw)
        if not lean:
            return _result(base, "unknown", reason="需要 Lean 4.8.0。")
        evaluate_one = _pilot if pid in judge.grade.ROWS else _native
        return _result(base, evaluate_one(pid, doc, base, lean))
    except (judge.Unmapped, submit.mapping_feedback.Clarification, judge.alignment.Unresolved) as exc:
        return _result(base, "unknown", "mapping-unresolved", reason=str(exc))
    except (judge.Invalid, judge.ast.ASTError, judge.grade.InvalidSubmission, UnicodeError, RecursionError) as exc:
        return _result(base, "unknown", "invalid-submission", reason=str(exc))
    except TimeoutExpired:
        return _result(base, "unknown", "referee-timeout", reason="Lean 证明搜索超时。")
    except _CertificateError as exc:
        stage = "certificate-audit-error" if proof_limits.current_phase() == "certificate-audit" else "certificate-replay-error"
        return dict(base, stage=stage, whole="not-graded", strict_result="not-graded", reason=str(exc)[:900])
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, IndexError) as exc:
        return _result(base, "unknown", reason=str(exc)[:900])
