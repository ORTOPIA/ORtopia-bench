"""Additional separation proofs replayed against the currently submitted terms."""

from pathlib import Path
from hashlib import sha256
import subprocess

import proof_limits
from whole import basis, reviewed_proofs
from . import r10

ROOT = Path(__file__).resolve().with_name("real31_extra")


def _train():
    # With a positive underuse penalty the mismatch at the first station
    # separates objective thresholds, not merely individual public plans.
    src = (r10.LIB / "r11/P0158.lean").read_text(encoding="utf8")
    src = src.split("theorem fullClaim :", 1)[0]
    src = src.replace("highLoad := 1/2", "highLoad := 1").replace("lowLoad := 0", "lowLoad := 1/2")
    src = src.replace("value data witness = 1", "value data witness = 0")
    src = src.replace("data witness w = (1 : ℝ)", "data witness w = (0 : ℝ)")
    src = src.replace("value data x = 0", "value data x = 1")
    return src + r"""
theorem threshold31 :
    (WholeReference.model pair).accepts data ∧
    (WholeReference.model pair).sense = .min ∧ (submitted pair).sense = .min ∧
    (∃ x, (WholeReference.model pair).feasible data x ∧
        (WholeReference.model pair).value data x = 0) ∧
    (∀ y, (submitted pair).feasible data y → (submitted pair).value data y = 1) :=
  ⟨legal, rfl, rfl, ⟨witness,works,cost⟩, rawValue⟩

theorem graph31 : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  apply PlanGraph.refOnly (a:=gold pair) (b:=submitted pair) data witness legal works _ (h pair)
  rintro ⟨x,hx,_,hv⟩
  have e : (1:ℝ) = 0 := (rawValue x hx).symm.trans (hv.trans cost)
  norm_num at e
end
"""


def _close():
    # A strictly increasing list entirely below the earliest candidate
    # terminal time forces a contradiction independently of all other lifts.
    src = r10._prefix("P0092", "WholeReference.model p")
    src += (r10.LIB / "P0092.lean").read_text(encoding="utf8").split("theorem impossible", 1)[0]
    # Shift the interruption into the day. Both normal schedules run
    # every five minutes and include the last control time of 54,100 s.
    clock = {
        "(400 : ℝ) + 600*i": "(if n=180 then (400:ℝ) else 3100) + 300*i",
        "(0:ℝ)<600": "(0:ℝ)<300",
        "⟨0,170,fun _ => []": "⟨53700,170,fun _ => []",
        "⟨.regular,400,500": "⟨.regular,54100,500",
        "⟨le_rfl, by norm_num [d]": "⟨by norm_num [d], by norm_num [d]",
        "if r then 50 else 190": "if r then 53750 else 53890",
        "change (0:ℝ) ≤ _": "change (53700:ℝ) ≤ _",
        "change (0:ℝ)+170 ≤ _": "change (53700:ℝ)+170 ≤ _",
        "exact add_nonneg q (valid": "exact add_nonneg (le_trans valid.1 q) (valid",
        "⟨rfl,0,by cases r <;> simp [d,sample]":
            "⟨rfl,if r then 179 else 170,by cases r <;> simp [d,sample]",
        "cases r <;> change (400:ℝ) = 400 + 600*((0:Nat):ℝ) <;> norm_num":
            """cases r
  · change (54100:ℝ) = 3100 + 300*((170:Nat):ℝ)
    norm_num
  · change (54100:ℝ) = 400 + 300*((179:Nat):ℝ)
    norm_num""",
    }
    for before, after in clock.items():
        if src.count(before) != 1:
            raise ValueError("Unexpected timetable proof syntax")
        src = src.replace(before, after)
    return src + r"""
theorem noTerminal (x : (submitted ()).Raw d) (hx : (submitted ()).feasible d x) : False := by
  let k := (x.1.timetable true).length - 1
  have hk : k < (x.1.timetable true).length := by
    have live := (hx.1 true).2.2.2
    exact Nat.sub_lt live (by decide)
  let j := x.2.2.2.2.2.2.2 true
  have l := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 true 10
  have hj : j < (d.referenceEta true).length := l.1
  have hp : (x.2.1 true k).phase = Phase.regular := l.2.1
  let t := fun i => (x.2.2.1 true true k i).2.2.1
  have start : (53870:ℝ) ≤ t 0 := by
    have q := (hx.2.2.2.2.2.2.2.2.1 true k hk).2 hp
    change (53700:ℝ) + 170 ≤ t 0 at q
    norm_num at q
    exact q
  have upper : t 10 < 54120 := by
    have matched : t 10 = (x.2.2.1 false true j 10).2.2.1 := l.2.2.2.2.1
    have q := hx.2.2.2.2.2.2.1 false true j (by simpa using hj)
    have anchor : (x.2.2.1 false true j 10).2.2.1 = x.2.2.2.1 false true j := by
      simpa using q
    have read : x.2.2.2.1 false true j = (sample 180).get ⟨j,hj⟩ :=
      (hx.1 true).2.2.1 ⟨j,hj⟩
    rw [matched,anchor,read]
    have small : j < 180 := by simpa [d,sample] using hj
    have hj' : (j:ℝ) < 180 := by exact_mod_cast small
    simp [sample]
    have smallR : (j:ℝ) ≤ 179 := by exact_mod_cast (show j ≤ 179 by omega)
    linarith only [smallR]
  have gap (i : Nat) (hi : i < 10) : t i + 25 ≤ t (i+1) := by
    have q := (hx.2.2.2.2.2.2.2.1 true true k i ⟨by simpa using hk, by simp [hp];omega⟩).1
    apply le_trans _ (le_of_eq q.symm)
    apply le_add_of_nonneg_right
    split
    · norm_num
    · apply Finset.sum_nonneg
      intro v _
      split <;> norm_num [d]
  have lower (i : Nat) (hi : i ≤ 10) : 53870 + (i:ℝ) * 25 ≤ t i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have prev := ih (by omega)
      have more := gap i (by omega)
      push_cast
      linarith
  have bound := lower 10 le_rfl
  norm_num at bound
  exact (not_lt_of_ge bound) upper
end Catch92
open Catch92

theorem threshold31 :
    (WholeReference.model ()).accepts d ∧
    (∃ x, (WholeReference.model ()).feasible d x) ∧
    ¬ (∃ y, (submitted ()).feasible d y) :=
  ⟨valid, ⟨run,feasible⟩,fun ⟨y,hy⟩ => noTerminal y hy⟩

theorem graph31 : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  apply PlanGraph.refOnly (a:=gold ()) (b:=submitted ()) d run valid feasible _ (h ())
  exact fun ⟨x,hx,_,_⟩ => noTerminal x hx
end
"""


def _neighbors():
    # The routing and mass lemmas are replayed on a new traffic instance.
    prefix = (r10.LIB.parent / "historylib/P0364.lean").read_text(encoding="utf8").split("-- On this instance", 1)[0]
    prefix = prefix.replace("neighbors := 0", "neighbors := 1")
    prefix = prefix.replace("(wave e t.val).map (fun r => [r])", "[]")
    return prefix + (ROOT / "P0364.lean").read_text(encoding="utf8")


def _shortcut():
    src = (r10.LIB.parent / "fixed_transfer/P0177.lean").read_text(encoding="utf8")
    return src.split("namespace ArbitraryCoordinates", 1)[0] + (ROOT / "P0177.lean").read_text(encoding="utf8")


def _normalized(pid):
    # Reuse only the lemma sources. Both the raw graph separator and the
    # optimization-level transfers are elaborated against the live model.
    from . import templates

    modules = templates.index()[pid][0]["modules"]
    normalization = templates.source(modules["Proof"]).decode("utf8")
    sink = templates.source(modules["Upgrade"]).decode("utf8").removeprefix("import Proof")
    return normalization + "\n" + sink + "\n" + (ROOT / (pid + ".lean")).read_text(encoding="utf8")


def _integrability():
    # Rebuild the released independent process. No negative-time policy,
    # historical decision or unproved probability-law premise is needed.
    from . import templates

    modules = templates.index()["P0486"][0]["modules"]
    kernel = templates.source(modules["Proof"]).decode("utf8")
    law = templates.source(modules["Upgrade"]).decode("utf8")
    imports = "".join(line + "\n" for line in law.splitlines() if line.startswith("import Mathlib."))
    boxes = kernel.split("theorem witnesses", 1)[0] + "end Visibility\n"
    arrival = kernel[kernel.index("theorem strictArrival"):kernel.index("theorem prefixDate")]
    setup = "open MeasureTheory Set Filter WholeReference\nopen scoped ENNReal Topology BigOperators\n"
    process = law[law.index("namespace Construct"):law.index("theorem R14result")]
    return (imports + boxes + setup + "namespace Demand\n" + arrival + "end Demand\n"
            + process + "end\n" + (ROOT / "P0486.lean").read_text(encoding="utf8"))


EXTRA = {
    "P0486": (_integrability, "separated-cost",
              "提交未要求利润可积。首单免费、次单报价为首单时刻平方倒数的负数，损失期望发散，提交使用的 Bochner 积分返回 0。合法实例的参考策略期望均至多为 −2。"),
    "P0489": (lambda: _normalized("P0489"), "equivalent",
              "几乎处处恢复所有时刻的库存、水龄及动作。提交的历史控制器可测性和有理数上确界费用均已核对，全部可达费用相同。逐点策略图因零测路径不同。"),
    "P0470": (lambda: _normalized("P0470"), "equivalent",
              "仅将没有出弧的终点等待规范为零。所有参考合法输入上，双向恢复后的其余公开决策和全部可达费用完全相同。原始逐点图不同。"),
    "P0177": (_shortcut, "equivalent",
              "剔除与操作端点重复的中间服务不会提高费用。双向恢复最优解和所有目标阈值，原始逐路径图存在不同。"),
    "P0364": (_neighbors, "separated-feasibility",
              "公开输入允许一个控制器请求至多一个邻居。参考用 take 截至现有控制器，提交要求再找一个不同的控制器。参考在空车流路径上满足所有时刻守恒，提交不可行。"),
    "P0278": (lambda: (ROOT / "P0278.lean").read_text(encoding="utf8"),"separated-cost",
              "公开输入允许车辆在零点前可用。三厂一单，参考允许货车提前出发，费用为 2。非负派遣时间令提交的所有可行解费用至少为 3599。"),
    "P0270": (lambda: (ROOT / "P0270.lean").read_text(encoding="utf8"), "separated-feasibility",
              "单车两站、一个乘客组。历史末站到达时刻为 10，折返时间为 2，允许发车至 11。提交误用首站历史，能在 10 发车；参考无可行方案。"),
    "P0092": (_close, "separated-feasibility",
              "参考时刻表间隔为 300 秒，控制点末班时刻为 54100 秒。参考可行，提交的末班车在十段行程后至少需要 54120 秒。"),
    "P0158": (_train, "separated-cost",
              "两站、双方向、每方向一班车。参考可行费用 0，提交模型的每个可行解费用均为 1。"),
}


def source(pid):
    fn, _, _ = EXTRA[pid]
    names = ["threshold31", "graph31"]
    return fn() + "".join("#print axioms " + name + "\n" for name in names), names


def check_ready(pid, work, compiler):
    if pid not in EXTRA or proof_limits.expired():
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(300):
            proof_limits.mark_phase("separation-" + pid)
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            src, names = source(pid)
            from . import reform38
            recovery = reform = None
            checked = reform38.attempt(pid, src, names, compiler, work)
            if checked:
                src, out, reform = checked
            elif pid == "P0470":
                src, out, recovery = reviewed_proofs.replay_completion(pid, compiler, work, src, names)
            else:
                out = basis.rows.run_lean(compiler, work, ["--stdin"], src)
                basis.rows.audit(out, names)
            if proof_limits.expired():
                return None
            submission = sha256((work / "Submission.lean").read_bytes()).hexdigest()
            reference = sha256((work / "WholeReference.lean").read_bytes()).hexdigest()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)

    _, status, detail = EXTRA[pid]
    evidence = dict(
        route="threshold-witness",
        status=status,
        scope="reference-only",
        criterion="¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q))",
        detail=detail,
        theorems=names,
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=submission,
        reference_sha256=reference,
        audit_sha256=sha256(out.encode()).hexdigest(),
    )
    effective = dict(evidence)
    from . import native39
    native39.attach(pid, effective, src, out, names, work)
    if reform:
        effective.update(reformulation_proof=reform, gate_sha256=reform["gate_sha256"])
    if status == "equivalent":
        evidence = dict(evidence, status="different", theorems=["graph31"])
        criterion = "thresholds-and-optimal-plans"
        if pid == "P0470":
            criterion = "projected-graph-and-exact-attainable-costs"
            effective.update(projection="Fleet31.project")
            if recovery:
                effective["recovery_proof"] = recovery
        elif pid == "P0489":
            criterion = "almost-sure-state-and-action-recovery-and-exact-attainable-costs"
        effective.update(criterion=criterion, theorems=["threshold31"])
    return dict(
        problem=pid,
        stage="lean",
        whole="different",
        criterion="lean-plan-1",
        scope="reference-only",
        certificate="refutation-of-whole-equivalence",
        business_status=status,
        strict_result="not-passed",
        proof_route="threshold-witness",
        strict_check=evidence,
        effective_check={"fixed": effective},
    )

