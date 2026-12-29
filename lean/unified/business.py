"""Source-level, all-feasible business pairs. Used only on evaluator-owned proofs.

The problem's meaning is fixed before considering the candidate. A proof of
a weaker theorem cannot decide the full graph. Raw graph discrepancies from
a broader domain are diagnostics until a counterexample applies on the
source domain. Do not consume a participant-supplied verdict or certificate.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json

from . import business_proofs, interface35, model36, reform38, semantic39

EDITION = "business-pairs-4"
ROOT = Path(__file__).resolve().parents[2]
INDEX_SHA = "46475b30f7ce34f471b6f089dacc979b5e6aa6942c50558268d2c28af9ecd552"


def _bytes(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


@lru_cache(maxsize=1)
def _index():
    raw = _bytes(Path(__file__).with_name("business_sources.json"))
    if sha256(raw).hexdigest() != INDEX_SHA:
        raise ValueError("business source manifest changed")
    return json.loads(raw)


def source_matches(pid):
    try:
        name, statement, model = _index()[pid]
        path = ROOT / name
        return (sha256(_bytes(path)).hexdigest() == statement
                and sha256(_bytes(path.parents[2] / "mathematical_model.tex")).hexdigest() == model)
    except (KeyError, OSError, ValueError):
        return False


# Review obligations are by problem definition, never by model or old grade.
# These are cases in which the public input or observable is not clearly
# coextensive with the statement. They must not be resolved by raw mismatch.
REVIEW = frozenset(business_proofs.obligations())


def _unproved():
    return ("incomplete", "source-review",
            "本次提交尚无覆盖原题全部合法输入和方案的双向证明，也没有适用的业务反例。")

# The nontrivial hypotheses are part of the public audit. No proof may
# silently discard an input because the submitted model rejects it.
SOURCE_SCOPES = {
    "P0013": ("business-definition", "按储能实物存量非负解释。"),
    "P0160": ("physical-quantities", "电池下限和车载充电功率为非负物理量。"),
    "P0179": ("lossless-input-recovery", "不参与索引延误约束的标量可精确还原，保留实际延误。"),
    "P0347": ("physical-quantities", "按距离定义，自距为零，距离门槛非负。"),
    "P0500": ("formula-domain", "按题面只对正整数名次和定义良好的条件平均距离求值。"),
    "P0517": ("almost-sure-process", "定价规则逐点相同。按题面比较成交概率和期望，不把无原子抽样的零概率平局当作另一个定价决定。"),
}

# Each special route has a checked, bidirectional theorem. A generic
# 'recovery' tag, objective threshold or optimal solution map is insufficient.
SEMANTIC_GRAPHS = {
    "P0490": ("Scope39.valid", "题面初始现货和在途量为零。每个合法库存状态的订货和费用均保留。"),
    "P0527": ("Travel39.complete", "按题面假定的真实稳态行驶时间极限，逐策略恢复可行性和费用。"),
    "P0528": ("Charge39.complete", "在参考要求各成本为有限实数的定义域，检查每项积分有定义，逐设计保留费用。"),
}


def select(r, direct, reason):
    """Return a proof kind, checked route and an explanation of any condition."""
    pid = r["problem"]
    if not source_matches(pid):
        return "incomplete", "source-binding", "题面或数学模型与核对版本不符。"
    if r.get("variants") is not None and direct != "pass":
        return "incomplete", "rule-variants", "需逐个检查解释分支。"
    if pid in REVIEW:
        spec = business_proofs.evidence(r)
        if spec:
            kind, theorem, note = business_proofs.conclusion(spec)
            # A match on a component cannot contradict a missing task.
            if kind == "counterexample" and direct == "pass" and theorem != "Business0506.missingSchedule":
                return "incomplete", "conflict", "业务反例与整模证明冲突，需核对两者的适用范围。"
            if direct != "pass" or pid == "P0506":
                return kind, theorem, note
    if pid == "P0506" and reason != "same-input-counterexample":
        return "incomplete", "coverage", "还需要单独核验有限队列调度和相应的期望折现持有成本。"
    if direct == "pass":
        if reason == "same-input-counterexample":
            return "incomplete", "conflict", "整模证据和额外反例冲突，须检查两者的范围。"
        return "exact", "PlanGraph.Equivalent", "原接口已证明每个可行决策及目标值双向一致。"
    recovered = interface35.recovery(r)
    if recovered:
        scope = recovered[1]["scope"]
        if scope == "reversible-objective-sign":
            if "SignedColumns.rawMismatch" in recovered[1]["theorems"]:
                return "counterexample", "SignedColumns.rawMismatch", "分配分支应最大化收入，提交最小化负收入。换号后可恢复，但原目标的值和方向不一致。"
            return "incomplete", "objective-sign", "仅验证换号后的模型，未核验原目标。"
        if pid == "P0080" and scope == "lossless-decoder":
            return _unproved()
        return "decoded", scope, "在全部参考输入上，按经核验的表示转换双向恢复每个决策和精确目标值。"

    proof = model36.evidence(r) or {}
    if proof.get("certified") is True:
        scope = proof["scope"]
        if scope == "standard-real-arithmetic" and proof["theorem"] == "Real36.allModels":
            return "source", scope, "按原题实数运算及整数限制比较全部可行决策和目标值。"
        if scope == "standard-operators" and proof["theorem"] == "R15.standard36":
            return "source", scope, "按题面规定的数学算子展开后，已证完整决策与目标图一致。"
        if pid in SOURCE_SCOPES and SOURCE_SCOPES[pid][0] == scope:
            return "source", scope, SOURCE_SCOPES[pid][1]

    semantic = semantic39.classify(r) or {}
    if pid in SEMANTIC_GRAPHS:
        theorem, detail = SEMANTIC_GRAPHS[pid]
        checked = semantic.get("semantic_evidence", {})
        if checked.get("kind") == "recovery" and theorem in checked.get("theorems", ()):
            return "source", theorem, detail

    reform = reform38.classify(r) or {}
    if (reform.get("scope") == "joint-equilibria-and-payoffs"
            and "Reform38.marketGraph" in r["effective_check"]["fixed"]["reformulation_proof"]["theorems"]):
        return "counterexample", "Reform38.valid", "提交最小化常数零，参考最大化各制造商利润。均衡交易可恢复，从交易重算利润不能代替原目标。"

    if direct == "fail":
        # A negative theorem is usable only for its applicable business scope.
        if pid in REVIEW:
            return _unproved()
        if reason == "same-input-counterexample":
            return "counterexample", "source-separation", "同一输入的独立反例已分离可行性、目标或必需业务输出。"
        if reform.get("scope") == "dominated-route-removal":
            return "counterexample", "lost-route", "题面保留全部合法操作。即使最优值相同，也不能删掉非最优路线。"
        if reform.get("scope") == "optimal-freight-policies":
            return "counterexample", "policy-set", "提交允许超运的目录动作。即使先过滤目录，逐状态最优限制仍会排除非最优发运策略。"
        if ("Transfer39.valid" in semantic.get("semantic_evidence", {}).get("theorems", ())
                and pid == "P0492" and r.get("contract_status") == "separated-observable"):
            return "counterexample", "update-value", "原题要求逐轮按状态更新。修改末轮策略才可恢复，原始反例的初始价值为 1 与 0。"
    if pid in REVIEW:
        return _unproved()
    return "incomplete", "no-business-proof", "缺少同一题意下的完整双向证明或适用反例。"


def assess(r, direct, reason):
    kind, route, note = select(r, direct, reason)
    pending = bool(r.get("mathematical_rows") or r.get("unscored_components"))
    if kind == "counterexample":
        verdict = "fail"
    elif pending or kind == "incomplete":
        verdict = "undetermined"
    else:
        verdict = "pass"
    return dict(edition=EDITION, criterion="BusinessDecision.Effective",
                verdict=verdict, kind=kind, route=route, note=note,
                pending_rows=pending, certifies_manuscript=False)

