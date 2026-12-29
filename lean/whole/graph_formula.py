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
from . import basis, formula19, submit, submit_proofs as proofs, submit_domains as arithmetic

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


def _check(lean, work, text, base, *, original=None):
    try:
        try:
            return _replay(lean, work, text, base)
        except ValueError:
            # A supplemental script may not elaborate against a different
            # formulation. Retry only the proof, never bypass an audit error.
            if original is None or proof_limits.current_phase() != "formula-graph-proof":
                raise
            baseline = original()
            if baseline == text:
                raise
            return _replay(lean, work, baseline, base)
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
    if "def projectionTest :" in text:
        basis.rows.audit(output, ["projectionTest"])
        if '"projection-separated"' in output.splitlines():
            base["business_status"] = "different-at-fixed-coordinates"
            base["effective_check"] = {"fixed": dict(
                status=base["business_status"], theorems=["projectionTest"], criterion="Projection.Same",
                detail="不比较目标时，同一输入和站点编号下公开方案的可行性仍有差异。")}
    if "def existenceTest :" in text:
        basis.rows.audit(output, ["existenceTest"])
        if '"existence-separated"' in output.splitlines():
            base["business_status"] = "separated-feasibility"
            base["effective_check"] = {"fixed": dict(
                status=base["business_status"], theorems=["existenceTest"],
                proof="TrainPair.lean", detail="一列专列只属于第一组起讫点。对第二组强制始发与截止时刻导致提交不可行，参考模型存在合法方案。")}
            if base.get("problem") == "P0353":
                from unified import native39
                base["lean_binding"] = {
                    "compiled_submission_sha256": sha256((work / "Predicates.lean").read_bytes()).hexdigest(),
                    "reference_sha256": sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
                }
                native39.attach("P0353", base["effective_check"]["fixed"], src, output,
                                ["existenceTest"], work, binding=base["lean_binding"])
    if "def revenueTest :" in text:
        basis.rows.audit(output, ["revenueTest"])
        if '"revenue-separated"' in output.splitlines():
            base["business_status"] = "separated-cost"
            base["effective_check"] = {"fixed": dict(
                status=base["business_status"], theorems=["revenueTest"],
                detail="参考允许的两段输入中，参考可取得收益 1，提交模型所有可行方案的收益均不超过 1/2。")}
    if "def robotDeliveryGap :" in text:
        basis.rows.audit(output, ["robotDeliveryGap"])
        if '"robot-cost-gap"' in output.splitlines():
            base["business_status"] = "separated-cost"
            base["effective_check"] = {"fixed": dict(
                status="separated-cost", theorems=["robotDeliveryGap"],
                scope="public-distance-matrix", sense="min",
                candidate_value=8, reference_lower_bound=9,
                witness={"parcels": 2, "zones": 1, "robots": 1,
                         "distance": [[2,1],[1,2]], "distance_limit": 1},
                detail="对角距离为 2 的完整矩阵满足公开输入定义。若将对角距离限定为零，该证书不适用。")}
    if "def onUsualArithmetic :" in text:
        basis.rows.audit(output, ["onUsualArithmetic"])
        if ('"arithmetic-certified"' in output.splitlines() and
                not {"Status.equivalent", "Pilot.Status.equivalent"}.intersection(output.splitlines())):
            base["arithmetic_certificate"] = dict(
                claim=CLAIM, status="conditional-equivalence",
                hypotheses=formula19.law_names(base["problem"]))
            from unified.r10 import specialize
            specialize(base["problem"], lean, work, src, base)
    if "def diagonalDistance :" in text:
        basis.rows.audit(output, ["diagonalDistance"])
        if '"diagonal-certified"' in output.splitlines():
            base["diagonal_certificate"] = dict(
                claim=CLAIM, status="conditional-equivalence",
                hypotheses=["∀ i, d.distance i i ≤ d.distanceLimit"])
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

def _pilot_text(pid, aligned, *, supplemental=True):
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
        from unified.real31 import collapse
        text += collapse(unfold)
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
    return (text.replace("def whole :", declarations + "def whole :") + branches +
            "  | exact .unknown\n" + (formula19.pilot(pid, unfold) if supplemental else ""))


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
        aligned = (work/"Submitted.lean").is_file()
        from unified import templates
        if pid in templates.PILOT:
            try:
                with proof_limits.attempt_window(120):
                    for n in ("PlanGraph.lean", "GraphTransfer.lean"):
                        basis.compile_module(compiler,work,Path(__file__).with_name(n))
                    template=templates.source(templates.PILOT[pid]).decode()
                    bound=template+"""
theorem verifiedPilot : ∀ p, PlanGraph.Equivalent
    (Contract.asModel p (Reference.model p)) (Contract.asModel p (Candidate.model p)) := effective
#print axioms verifiedPilot
"""
                    output=basis.rows.run_lean(compiler,work,["--stdin"],bound)
                    basis.rows.audit(output,["verifiedPilot"])
                base["judge_sha256"] = sha256(bound.encode()).hexdigest()
                base["judge_log_sha256"] = sha256(output.encode()).hexdigest()
                base.update(proof_route="checked-pilot", effective_check={"fixed":{
                    "status":"equivalent", "theorems":["verifiedPilot"],
                    "source_sha256":sha256(bound.encode()).hexdigest()}})
                return "equivalent"
            except (ValueError,TimeoutExpired):
                pass
        verdict = _check(compiler, work, _pilot_text(pid, aligned), base,
                         original=lambda: _pilot_text(pid, aligned, supplemental=False))
        from unified.real31 import inspect_domains
        inspect_domains(pid, compiler, work, aligned, verdict, base)
        if aligned:
            from unified import supplement
            verdict = supplement.formula(pid, work, compiler, base, verdict, "Candidate")
        # The operator dictionary is part of the strict quantifier over p.
        # Keep a real-arithmetic certificate independent of this refutation.
        operator = base.get("nonarithmetic_counterexample", {})
        if verdict == "unknown" and operator.get("status") == "different":
            base["strict_check"] = operator
            base["certificate"] = "refutation-of-whole-equivalence"
            return "different"
        return verdict
    with TemporaryDirectory(prefix="graph-pilot-") as tmp:
        path = Path(tmp) / "candidate.json"
        path.write_bytes(data)
        return judge.grade.grade(pid, path, lean, whole_only=True, inspect_build=inspect)

def _guard(n, guard, profile, rows, pid=None):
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
           "  classical", "  first", *formula19.guard_proof(pid, guard),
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


_NATIVE_FINITE = r"""
-- A pair of endpoint selectors reduces a finite double sum to one cell.
private theorem graphCell {m n : ℕ} (a : Fin m) (b : Fin n) (f : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, if a = i ∧ b = j then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem graphForallCell {m n : ℕ} (a : Fin m) (b : Fin n)
    (f : Fin m → Fin n → Prop) :
    (∀ i j, a = i ∧ b = j → f i j) ↔ f a b := by
  constructor
  · exact fun h => h a b ⟨rfl, rfl⟩
  · rintro h i j ⟨rfl, rfl⟩
    exact h

private theorem graphForallIndex {m : ℕ} (a : Fin m) (f : Fin m → Prop) :
    (∀ i, a = i → f i) ↔ f a := by
  constructor
  · exact fun h => h a rfl
  · rintro h i rfl
    exact h

private theorem graphForallTrue (α : Sort _) : (∀ _ : α, True) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

private theorem graphBitLe (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0)) ↔ (P → Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphBitOff (b : Bool) :
    ((if b = true then (1 : ℝ) else 0) = 0) ↔ b = false := by
  cases b <;> simp

private theorem graphSelectCost (v : ℝ) (P : Prop) [Decidable P] :
    v * (if P then (1 : ℝ) else 0) = if P then v else 0 := by
  by_cases h : P <;> simp [h]

private theorem graphSelectCostFilter (v : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    v * (if P then (if Q then (1 : ℝ) else 0) else 0) = if Q ∧ P then v else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]
"""


_NATIVE_PRODUCTS = r"""
-- Both directions are needed for a network whose vertex type is a sum.
-- In particular, neither side of the sum is required to be inhabited.
private theorem graphSumNodes {α β : Type} (f : Sum α β → Prop) :
    (∀ x, f x) ↔ (∀ a, f (.inl a)) ∧ (∀ b, f (.inr b)) := by
  constructor
  · exact fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨l, r⟩ (a | b)
    · exact l a
    · exact r b

private theorem graphSumLeft {α β : Type} (a b : α) :
    ((Sum.inl a : Sum α β) = .inl b) ↔ a = b := by simp

private theorem graphSumRight {α β : Type} (a b : β) :
    ((Sum.inr a : Sum α β) = .inr b) ↔ a = b := by simp

private theorem graphSumLR {α β : Type} (a : α) (b : β) :
    Sum.inl a ≠ Sum.inr b := by simp

private theorem graphSumRL {α β : Type} (a : α) (b : β) :
    Sum.inr b ≠ Sum.inl a := by simp

private theorem graphBitOn (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 1) ↔ P := by
  by_cases p : P <;> simp [p]

private theorem graphMask (P : Prop) [Decidable P] (v : ℝ) :
    (if P then (1 : ℝ) else 0) * v = if P then v else 0 := by
  by_cases p : P <;> simp [p]

private theorem graphProduct (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
    if Q ∧ P then 1 else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphProductDomain (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = 0 ∨
     (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = 1) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphProductBounds (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0) ∧
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≤ (if P then (1 : ℝ) else 0) ∧
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) ≥
       (if Q then (1 : ℝ) else 0) + (if P then (1 : ℝ) else 0) - 1 := by
  by_cases p : P <;> by_cases q : Q <;> norm_num [p, q]
"""


def _binary_product(expr):
    """Enable an optional proof search, never a scoring or AST rewrite rule."""
    if not isinstance(expr, list) or not expr:
        return False
    if expr[0] == "binary" and len(expr) == 2 and isinstance(expr[1], list) and expr[1][:1] == ["mul"]:
        return True
    return any(_binary_product(t) for t in expr[1:])


def _native_text(profile, rows, pid=None, *, supplemental=True):
    from . import graph_native_rules
    products = any(_binary_product(row.get("expr")) for row in rows)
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
""", _NATIVE_FINITE, *((_NATIVE_PRODUCTS,) if products else ()), _SAME, graph_native_rules.helpers(pid), """
def onCoordinates : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  classical
  first"""]
    if supplemental and pid == "P0353":
        from unified import rail_gap31
        src.append(rail_gap31.branch(profile, rows))
    if profile.witnesses:
        p = profile.witnesses[0][0]
        src.extend(["  | ortopia_try 50000 =>", "    apply Finding.different", "    intro h",
                    f"    have bad := (h ({p})).1", "    contradiction"])
    if supplemental and pid == "P0095" and not profile.coordinate_certificate:
        src.append((Path(__file__).parent / "reformulation" / "Segments.lean").read_text(encoding="utf8"))
    if supplemental and (branch := formula19.native(pid, profile, rows)):
        src.append(branch.rstrip())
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
        src.extend(graph_native_rules.tactic(pid, expanded, isobj))
        if not isobj:
            src.append(f"        | ortopia_try 180000 => ({transfer})")
        # Normalize arithmetic inside each predicate, never AC-sort the
        # conjunction of all constraints. Each direction requires a proof.
        algebra = "sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, mul_one, one_mul"
        normalized = f"{shared}, graphIndicator01, ge_iff_le, {algebra}"
        finish = "ring" if isobj else transfer
        if products:
            if not isobj:
                # Revisit the unprojected sum type before its image under
                # a numbering equivalence hides the two families of rows.
                src += ["        | ortopia_try 700000 =>",
                        "          rw [← cover_constraint p d x]",
                        f"          simp only [gradingModel, {expanded}, graphIndicator01, graphProductDomain, graphProductBounds, graphForallTrue]",
                        "          simp only [graphSumNodes, graphSumLeft, graphSumRight, graphSumLR, graphSumRL, Equiv.apply_eq_iff_eq,",
                        "            graphBitLe, graphBitOn, graphForallIndex, imp_and, forall_and, ge_iff_le,",
                        "            ite_false, Finset.sum_const_zero, sub_zero, sub_mul, graphMask, Finset.sum_sub_distrib, zero_sub]",
                        f"          all_goals ({transfer})"]
            else:
                src += ["        | ortopia_try 180000 =>",
                        f"          simp only [{shared}, graphProduct]",
                        "          all_goals simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]"]
        finite_laws = ("graphCell, graphForallCell, graphForallIndex, graphForallTrue, "
                       "eq_self, neg_mul, graphIndicator01, ge_iff_le, forall_and, imp_and")
        src.append(f"        | ortopia_try 620000 => (simp only [{expanded}, {finite_laws}, {algebra}] <;> ({finish}))")
        if isobj:
            # A constant branch can hide a polynomial identity. Normalize the
            # condition before ring, after all branch-specific guards passed.
            src.append(f"        | ortopia_try 300000 => (norm_num [{expanded}] <;> ring)")
        if not isobj:
            # Keep index order immaterial: apply quantified facts to the
            # target's local coordinates rather than permuting binder trees.
            src += ["        | ortopia_try 500000 =>",
                    f"          simp only [{shared}, graphIndicator01, graphForallTrue, forall_and, ge_iff_le, gt_iff_lt]",
                    "          simp only [Finset.mul_sum, graphSelectCostFilter, graphSelectCost, graphBitLe, graphBitOff]",
                    "          constructor <;> simp only [and_imp] <;> intros",
                    "          all_goals repeat' (first | assumption | apply And.intro)",
                    "          all_goals intros",
                    "          all_goals solve_by_elim"]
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
    if supplemental and pid == "P0347":
        src.append(formula19.diagonal())
        from . import real31
        src.append(real31.robot_cost(sub_defs))
    if supplemental and pid == "P0353" and not profile.coordinate_certificate:
        src.append((Path(__file__).parent / "reformulation" / "TrainPair.lean").read_text(encoding="utf8"))
        # Repeat the terminal-station witness with all value obligations
        # dropped. The new proposition must be proved against this submission.
        src.append((Path(__file__).parent / "reformulation" / "Projection.lean").read_text(encoding="utf8"))
        branch = formula19.native(pid, profile, rows).replace("PlanGraph.refOnly", "Projection.refOnly")
        branch = branch.replace("⟨y,hy,hp,_⟩", "⟨y,hy,hp⟩")
        src += ["def projectionTest : Finding (∀ p, Projection.Same (WholeReference.model p) (submitted p)) := by",
                "  classical", "  first", branch.rstrip(), "  | exact .unknown",
                "#print axioms projectionTest",
                '#reduce match projectionTest.status with | .different => "projection-separated" | _ => "projection-open"']
    if supplemental and pid == "P0095" and not profile.coordinate_certificate:
        # A fixed two-piece instance. Quantify over all candidate lifts and
        # even over all selections, rather than requiring a matching plan.
        p, d, x = profile.witnesses[-1]
        src.append(f"""
def revenueTest : Finding (∃ (p : Parameter) (d : Input p) (x : Raw p),
    (goldModel p).accepts d ∧ (goldModel p).sense = .max ∧ (userModel p).sense = .max ∧
    (goldModel p).feasible d x ∧ (goldModel p).value d x = 1 ∧
    ∀ y, (userModel p).feasible d y → (userModel p).value d y ≤ (1:ℝ) / 2) := by
  classical
  first
  | ortopia_try 3500000 =>
    apply Finding.equivalent
    refine ⟨{p}, {d}, {x}, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [{defs}] <;> norm_num [{norms}]
    · simp only [{defs}] <;> norm_num [{norms}]
    · simp only [{defs}] <;> norm_num [{norms}]
    · intro y hy
      simp only [{defs}] at hy ⊢
      norm_num [{norms}] at hy ⊢
      revert hy
      simp only [and_imp]
      intros
      linarith
  | exact .unknown
#print axioms revenueTest
#reduce match revenueTest.status with | .equivalent => "revenue-separated" | _ => "revenue-open"
""")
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
            src.extend(_guard(i, g, profile, rows, pid) for i,g in enumerate(block,start))
            proofs.module(compiler, work, module, "\n".join(src))
            states = proofs.findings(compiler, work, [module], [f"guard{i}" for i in range(start,start+len(block))])
            if any(status != "equivalent" for status in states.values()):
                base["arithmetic_domain"] = {"status":"unknown"}
                from unified import live
                if live.refute_predicate_direction(profile,work,compiler,base):
                    return "different"
                if pid == "P0039":
                    prefix = _native_text(profile, rows, pid).split("def onCoordinates :", 1)[0]
                    extra = {}
                    from . import real31
                    feasible = prefix + real31.drone(profile, rows, guards)
                    try:
                        verdict = _check(compiler, work, feasible, extra)
                    except _CertificateError:
                        if proof_limits.current_phase() == "certificate-audit":
                            raise
                        verdict = "unknown"
                    if verdict == "equivalent":
                        base["feasible_domain_certificate"] = dict(
                            claim=CLAIM, status="equivalent", checks=len(guards), **extra)
                        base["business_status"] = "equivalent"
                        base["effective_check"] = {"fixed": dict(
                            status="equivalent", criterion=CLAIM,
                            scope="all-reference-instances", theorems=["whole"],
                            method="both-feasible-domains", arithmetic_guards=len(guards),
                            source_sha256=extra["judge_sha256"])}
                        # The audited first conjunct is the exact graph criterion.
                        # The second covers arithmetic on every feasible lift on
                        # either side. Keep the off-domain guard result separate.
                        base["proof_route"] = "both-feasible-domains"
                        return "equivalent"
                return "unknown"
        base["arithmetic_domain"] = {"status":"proved", "checks":len(guards)}
        if pid == "P0347":
            from unified import semantic32
            for name in ("PlanGraph.lean", "GraphTransfer.lean"):
                basis.compile_module(compiler, work, Path(__file__).with_name(name))
            interpreted = semantic32.check_ready(pid, work, compiler, None)
            if interpreted is not None:
                base["semantic_check"] = interpreted
                base["lean_binding"] = {
                    "compiled_submission_sha256": sha256((work / "Predicates.lean").read_bytes()).hexdigest(),
                    "reference_sha256": sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
                }
        from unified import templates
        if any(t["source"]=="Predicates" for t in templates.index().get(pid, ())):
            for n in ("PlanGraph.lean", "GraphTransfer.lean"):
                basis.compile_module(compiler, work, Path(__file__).with_name(n))
            notes = []
            receipt = templates.prove(pid, work, compiler, notes, "Predicates")
            if notes:
                base["additional_proofs"] = notes
            if receipt is not None:
                check = receipt["effective_check"]["fixed"]
                base.update(receipt, judge_sha256=check["gate_sha256"],
                            judge_log_sha256=check["audit_sha256"])
                return receipt["whole"]
        verdict = _check(compiler, work, _native_text(profile, rows, pid), base,
                         original=lambda: _native_text(profile, rows, pid, supplemental=False))
        from unified import supplement
        return supplement.formula(pid, work, compiler, base, verdict, "Predicates")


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
