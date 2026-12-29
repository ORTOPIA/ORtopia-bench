"""Post-checks on the current typed Submission module. No verdict lookup.

A criterion that compares thresholds rather than individual raw lifts accepts
a tight epigraph and handles equivalent min/max sign conventions. The reverse
implication is proved separately for models with a single value per plan.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import proof_limits
from whole import basis
from whole.open_helpers import TACTIC

HERE = Path(__file__).with_name("reformulation")
GOLD = "def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := "
REAL = re.compile(r"(?m)^(?:noncomputable\s+)?(?:abbrev|def) Value\b[^\n]*?:=\s*ℝ\s*(?:--.*)?$")


def _transfer(lifts, defs):
    # Hints instantiate existential witnesses. Lean must prove feasibility,
    # equality of the observed decision AND domination on the same witness.
    def attempt(lift):
        return f"""      | ortopia_try 95000 =>
        refine ⟨{lift}, ?_, ?_, ?_⟩
        all_goals
          solve
          | assumption
          | rfl
          | exact le_rfl
          | (simp only [{defs}, Effective.cost, neg_neg, sub_nonneg, neg_le_neg_iff,
               and_true, true_and, and_self, and_assoc, Prod.mk.injEq, le_refl] at hx ⊢
             all_goals
               first | rfl | assumption | ortopia_from hx
                     | (constructor <;> first | rfl | assumption | ortopia_from hx | exact le_rfl)
                     | (have h := And.intro hx hd; ortopia_from h)
                     | linarith)
"""
    return "    · intro d hd x hx\n      first\n" + "".join(attempt(x) for x in lifts)


def generic_source(gold, raw, definitions):
    heading = GOLD + gold + "\n" + (HERE/"Transfers.lean").read_text(encoding="utf8")
    defs = ", ".join(dict.fromkeys(("gold", "submitted", *definitions)))
    fwd, rev = ["x"], ["x"]
    if "×" in raw:
        fwd = ["(x,(gold p).value d x)", "(x,-(gold p).value d x)", "((gold p).value d x,x)", "x"]
        rev = ["x.1", "x.2", "x"]
    return heading + f"""
def rigidProof : Pilot.Finding
    ((∀ p, Effective.Equivalent (gold p) (submitted p)) →
     (∀ p, PlanGraph.Equivalent (gold p) (submitted p))) := by
  first
  | ortopia_try 170000 =>
    apply Pilot.Finding.equivalent
    intro h p
    apply Effective.rigid _ _ _ (h p)
    all_goals
      first
      | rfl
      | (intro d hd x y hx hy e
         simp only [gold, submitted, WholeReference.model] at e
         first | subst y; rfl | rfl)
  | exact .unknown

def effectiveSearch : Pilot.Finding (∀ p, Effective.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 490000 =>
    apply Pilot.Finding.equivalent
    intro p
    constructor
{_transfer(fwd, defs)}{_transfer(rev, defs)}  | exact .unknown
end
#print axioms Effective.recover
#print axioms Effective.thresholds
#print axioms rigidProof
#print axioms effectiveSearch
#reduce rigidProof.status
#reduce effectiveSearch.status
"""


# Only trusted proof scripts may be selected here. A selection is never
# evidence. The named theorem must compile against the live Submission.
_CONDITIONS = {
    "P0506": "零路径和每条布朗路径均右连续且有左极限。满概率事件向上封闭并对有限交封闭。适应性与期望尊重几乎处处相同的版本。积分只取决于非负时间。详见 CompleteControl.Laws。",
    "P0524": "满概率事件对蕴含和两两交封闭。零长度区间的积分为零，三个计数过程以概率一从零开始。",
    "P0526": "对于每个正实数 t，实数幂满足 0 的 t 次方为 0。",
    "P0507": "折现积分只依赖非负时刻上的被积函数。",
    "P0513": "基准和充分努力强度分别为 0、1。可预测策略只取这两种强度，支付分解中两种分量均非负时累计支付非负。",
    "P0514": "满概率等价于每个情景成立，期望满足可加、齐次和有限求和交换。该前提不覆盖零概率情景。",
    "P0519": "满概率事件向上封闭且对可数交封闭。每个可见的局部库存、到货和需求组合都能在任意满概率事件中实现。",
    "P0525": "同步平移港口输入和策略下标。概率一与条件均值满足 Refuel.Laws 所列支撑、常量、可加、几乎处处相等和塔式法则，要求对所有涉及的函数成立。",
    "P0531": "负时间的累计决策补零。持有成本忽略零时刻单点，成本与有限增量只依赖非负时间上的路径。",
    "P0532": "事件质量由单位正方形上总质量为 1 的概率表示给出。",
    "P0533": "高斯分布一阶矩有限，边际一致则截断矩一致，截断矩上界可加，截断矩一致有界与一阶矩有限相对应。",
    "P0534": "滤过包含全集，对补、交、并封闭，随日期递增。",
}


def _replay(compiler, work, text, names):
    with proof_limits.attempt_window(300):
        output = basis.rows.run_lean(compiler, work, ["--stdin"], text)
    basis.rows.audit(output, names)
    return output


_SPECIAL = {"P0154", "P0448", "P0475", "P0495", "P0539"}


SIGNED_PIN = "3439b0cad6e3d1497a9e591bc2a7322f18aaa37d2b1145d45ab15c6c327804fd"
SIGNED_TARGETS = ("SignedColumns.roundTrip", "SignedColumns.value", "SignedColumns.recover",
                  "SignedColumns.primalSense", "SignedColumns.rawMismatch")


def _signed_recovery(compiler, work, source, names):
    # Certify reversible sign conversion for ALL feasible values. The weaker
    # threshold theorem is retained separately if this stronger replay fails.
    gate = (HERE / "SignedColumns.lean").read_text(encoding="utf8")
    if sha256(gate.encode()).hexdigest() != SIGNED_PIN:
        raise ValueError("Changed objective recovery theorem")
    combined = source + "\n" + gate
    log = _replay(compiler, work, combined, [*names, *SIGNED_TARGETS])
    if proof_limits.expired():
        return None
    return dict(status="equivalent", criterion="decoded-plan-and-value",
                scope="reversible-objective-sign", input="identity",
                theorems=list(SIGNED_TARGETS), source_sha256=SIGNED_PIN,
                gate_sha256=sha256(combined.encode()).hexdigest(),
                audit_sha256=sha256(log.encode()).hexdigest(),
                compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest())


def _special(pid, compiler, work, prefix, gold):
    if pid not in _CONDITIONS and pid not in _SPECIAL:
        return None
    file = HERE / (pid + ".lean")
    text = file.read_text(encoding="utf8")
    names = {"P0475": ["effective", "Equilibrium31.solutions", "Equilibrium31.bestResponses"],
             "P0495": ["ActualTrip.businessDifference"],
             "P0154": ["separatedTime"],
             "P0525": ["Refuel.business", "Refuel.deterministic"]}.get(pid, ["effective"])
    if pid == "P0154":
        from whole import early187_self
        text = early187_self.alternatives(pid)[1] + text
    if pid == "P0448":
        text = (HERE / "Transfers.lean").read_text(encoding="utf8") + text
        names = ["Effective.recover", "Effective.thresholds", "effective"]
    source = prefix + GOLD + gold + "\n" + text
    result = {"proof": file.name, "theorems": names}
    recovery = None
    if pid == "P0448" and gold == "WholeReference.model p":
        try:
            recovery = _signed_recovery(compiler, work, source, names)
        except (OSError, ValueError, subprocess.TimeoutExpired):
            pass
    from unified import reform38
    checked = (reform38.attempt(pid, source, names, compiler, work)
               if gold == "WholeReference.model p" else None)
    if recovery:
        result["recovery_proof"] = recovery
    elif checked:
        _, _, proof = checked
        result["reformulation_proof"] = proof
        for key in ("compiled_submission_sha256", "reference_sha256", "gate_sha256", "audit_sha256"):
            result[key] = proof[key]
    else:
        _replay(compiler, work, source, names)
    if pid == "P0448":
        result.update(status="equivalent", scope="all-reference-instances",
                      decoder="Columns.decode", method="two-way-no-worse",
                      detail="不可用列的分配置零。原问题按相反数统一收入方向，对偶分支保留原估值。")
    elif pid == "P0154":
        result.update(status="separated-observable", observable="train-entry-times",
                      detail="存在提交可行的列车进入时刻，参考模型无论如何改变其他变量都无法实现。")
    elif pid == "P0539":
        result.update(status="equivalent", scope="all-reference-instances",
                      decoder="SignalHistory.output",
                      detail="保留所有本地合法信号历史的动作，只补齐超出字母表的无效动作。")
    elif pid == "P0475":
        result.update(status="equivalent", decoder="WholeReference.profit",
                      criterion="all-joint-equilibria-and-individual-profits",
                      scope="all-reference-instances",
                      detail="提交最优方案恰为全部联合均衡，各厂商均无获利偏离。可从公开方案恢复每家利润。原题没有按利润再次筛选均衡。")
    elif pid == "P0495":
        result.update(status="separated-observable", observable="passenger-completion",
                      detail="在同一合法输入下，提交允许报告乘客完成行程。参考模型的任一可行轨迹均无法产生该完成记录。")
    else:
        result.update(status="conditional-equivalence", condition=_CONDITIONS[pid])
        if pid == "P0506":
            result["decoder"] = "CompleteControl.output"
        elif pid == "P0531":
            result["decoder"] = "NonnegativeTime.output"
    return result


# Reuse only the witness construction, never the preceding verdict. Reprove
# the stronger proposition with no objective equality in the local context.
_EXISTENCE = {"P0028", "P0508", "P0515"}
_PROJECTION = {"P0048", "P0051", "P0057", "P0174", "P0490", "P0529"}


def _separate(pid, compiler, work, prefix, gold):
    from whole import transfer_extensions
    _, helpers, branch = transfer_extensions.alternatives(pid)
    head = prefix + GOLD + gold + "\n" + helpers + "\n"
    if pid == "P0009":
        text = (HERE / "P0009.lean").read_text(encoding="utf8")
        _replay(compiler, work, head + text, ["effective"])
        return dict(status="separated-cost", theorems=["effective"], proof="P0009.lean",
                    detail="同一参考允许的输入中，缺货成本为负。参考可行解达到 −1，提交的所有可行解目标值均不低于 0。")
    body = branch.split("apply Pilot.Finding.different\n", 1)
    if len(body) != 2:
        raise ValueError("No standalone witness")
    body = body[1]
    if pid in _EXISTENCE:
        relation = "PreservesExistence"
        body = body.replace("PlanGraph.refOnly", "Projection.empty")
        body = re.sub(r"(rintro ⟨\w+,\s*\w+),\s*_,\s*_⟩", r"\1⟩", body)
        status = "separated-feasibility"
        detail = "存在同一参考允许的输入，参考有可行方案，提交不存在任何可行方案。无需比较目标或对齐决策坐标。"
    else:
        relation = "Same"
        body = body.replace("PlanGraph.refOnly", "Projection.refOnly").replace(
            "PlanGraph.candOnly", "Projection.candOnly").replace(
            "OrtopiaWitness.excludesPlan", "Projection.excludesPlan")
        body = re.sub(r"(rintro ⟨\w+,\s*\w+,\s*\w+),\s*_⟩", r"\1⟩", body)
        status = "different-at-fixed-coordinates"
        detail = "忽略目标和全部辅助变量后，可行方案的投影仍不同。若另有坐标转换或输入约定，需独立核验。"
    text = (HERE / "Projection.lean").read_text(encoding="utf8") + f"""
theorem separatedProjection :
    ¬ (∀ p, Projection.{relation} (gold p) (submitted p)) := by
{body}
end
#print axioms separatedProjection
"""
    _replay(compiler, work, head + text, ["separatedProjection"])
    return dict(status=status, theorems=["separatedProjection"], proof="Projection.lean",
                criterion="Projection." + relation, detail=detail)


def check(pid, compiler, work, prefix, gold, compiled, definitions, strict, *, real):
    issues = []
    from whole import reviewed_proofs
    proof_limits.mark_phase("reviewed-reformulation")
    try:
        extra = reviewed_proofs.prove(pid, compiler, work, prefix, gold, compiled)
        if extra is not None:
            return extra
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        issues.append({"step": "reviewed", "issue": type(exc).__name__, "detail": str(exc)[:1600]})
    # A failed specialization may reflect a different submission shape. Keep
    # independent projection and cost proofs available under the same deadline.
    if not proof_limits.expired() and (pid in _EXISTENCE or pid in _PROJECTION or pid == "P0009"):
        proof_limits.mark_phase("reformulation-projection")
        try:
            evidence = _separate(pid, compiler, work, prefix, gold)
            return dict(evidence, issues=issues) if issues else evidence
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            issues.append({"step": "projection", "issue": type(exc).__name__, "detail": str(exc)[:320]})
    if (not proof_limits.expired() and (pid in _CONDITIONS or pid in _SPECIAL)
            and not compiled.get("dispatch_trace")):
        proof_limits.mark_phase("reformulation-specific")
        try:
            evidence = _special(pid, compiler, work, prefix, gold)
            if evidence is not None:
                return dict(evidence, issues=issues) if issues else evidence
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            # A different submission need not fit the structured proof.
            # In particular, failure is NOT evidence of inequivalence.
            issues.append({"step": "specific", "issue": type(exc).__name__, "detail": str(exc)[:320]})
    if real and not proof_limits.expired():
        proof_limits.mark_phase("reformulation-transfers")
        try:
            names = ["Effective.recover", "Effective.thresholds", "rigidProof", "effectiveSearch"]
            text = generic_source(gold, compiled["raw_type"], definitions)
            output = _replay(compiler, work, prefix + text, names)
            found = re.findall(r"(?m)^Pilot\.Status\.(equivalent|unknown)\s*$", output)
            if len(found) != 2:
                raise ValueError("ambiguous answers in transfer search")
            rigid, direct = (status == "equivalent" for status in found)
            if direct and strict == "different" and rigid:
                raise ValueError("inconsistent certificates")
            if direct:
                return dict(status="equivalent", scope="public-inputs-and-plans",
                            method="two-way-no-worse", theorems=names, issues=issues)
            if rigid and strict == "different":
                return dict(status="different-at-fixed-coordinates",
                            scope="public-inputs-and-plans", theorems=["rigidProof"],
                            requires="strict-refutation", issues=issues,
                            detail="已证明在原接口和相同决策坐标下，即使允许收紧松弛量也存在差异。跨坐标或其他输入约定仍需独立证明。")
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            issues.append({"step": "transfers", "issue": type(exc).__name__, "detail": str(exc)[:320]})
    return {"status": "counterexample-needs-review" if strict == "different" else "unresolved",
            "issues": issues, "scalar_cost": real}


def attach(receipt, proofs):
    if not proofs:
        return
    receipt["effective_check"] = proofs
    if receipt.get("business_status") == "equivalent" or receipt.get("objective_obstruction"):
        return
    if len(proofs) != 1 or "fixed" not in proofs:
        return
    status = proofs["fixed"]["status"]
    receipt["business_status"] = status

