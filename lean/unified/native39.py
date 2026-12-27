"""Audit native separation theorems, independently of the graph verdict.

The types of the named lemmas are part of the trusted checker. A candidate
only supplies its model, never a witness, a proof or an interpretation label.
"""
from hashlib import sha256
from pathlib import Path

from . import semantic39, interface35

# This table describes proof obligations, never the outcome of a submission.
_THRESHOLD = {
    "P0092": ("feasibility", "A feasible reference run exists. No submitted terminal state can be feasible."),
    "P0158": ("strict-bound", "The reference attains cost 0. Every feasible submitted cost is 1."),
    "P0270": ("feasibility", "A submitted decision exists on an admitted input with no feasible reference plan."),
    "P0278": ("strict-bound", "The reference attains cost 2. Every feasible submitted cost is at least 3599."),
    "P0364": ("feasibility", "The reference admits a feasible choice and no submitted neighbor is feasible."),
}
_HISTORY = {
    "P0057": ("strict-bound", "The reference attains cost -4. Every feasible submitted cost is at least -3."),
    "P0481": ("feasibility", "The grid schedule is physically feasible. No submitted plan satisfies the hard rows."),
    "P0504": ("strict-bound", "On a deterministic renewal network with Lebesgue holding costs the reference "
              "attains 1. Every submitted cost is at least exp(1)."),
    "P0508": ("feasibility", "On a singleton probability law there is a feasible offer and no submitted contract."),
}
_OTHER = {
    "P0353": ("feasibility", "On a two-pair input the reference schedules a dedicated train and no submitted schedule exists."),
    "P0431": ("unbounded", "The reference costs are nonnegative. Submitted costs are unbounded below on the same input."),
    "P0059": ("observable", "The two clocks are causally interconvertible. Reindexing matches the scored second "
              "decision on every action of this witness. Long-run value recovery remains open."),
    "P0512": ("observable", "The extra incentive tests occur at starts. The summary clock rules out "
              "every reference plan but fixes gains independently of the contract. It does not establish "
              "such a separation for a controlled point process."),
    "P0047": ("feasibility", "Two required stops only connect to each other. A reference plan exists. "
              "Coverage forces a cycle which the submitted ranks prohibit in every plan."),
    "P0081": ("feasibility", "The reference serves both requests on a cycle. The station closes before "
              "any last stop can reach it. The submitted cut forces a last stop in every plan."),
    "P0450": ("threshold", "A reference cost is strictly below every submitted cost on one admitted input."),
}
SPECS = {**_THRESHOLD, **_HISTORY, **_OTHER}


def no_replacement(pid, src, names):
    tail = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    return src + tail, [*names, "Trial" + pid + ".noReplacement"]


def switch_rows(src, names):
    tail = (Path(__file__).with_suffix("") / "P0512.lean").read_text(encoding="utf8")
    return src + tail, [*names, "Switch39.starts", "Switch39.summaryOnly"]


def _matches(pid, src, names):
    if pid in _THRESHOLD:
        from . import real31_extra
        return (src, names) == real31_extra.source(pid)
    if pid in _HISTORY:
        from . import history
        import re
        return src == history.source(pid) and names == re.findall(r"(?m)^#print axioms (\S+)", src)
    if pid == "P0059":
        from . import clock59
        return (src == clock59.source()
                and names == ["Clock59." + n for n in clock59._NAMES])
    if pid in ("P0047", "P0081"):
        from . import separate30, observables31
        code, targets = separate30.source(pid)
        return (src, names) == no_replacement(
            pid, code + observables31.extend(pid), targets + ["Trial" + pid + ".observableGap"])
    if pid == "P0450":
        from . import objective
        return (names == ["Lift450.admitted", "Lift450.feasible", "scoreDifference", "scoreGap"]
                and src == objective._prefix() + (objective.effective_search.HERE / "Lift450.lean").read_text(encoding="utf8"))
    if pid == "P0431":
        from whole import business_graph
        return names == ["separatedByCost"] and src.endswith(business_graph.cost_gate(pid, "WholeReference.model p"))
    if pid in ("P0353", "P0512"):
        root = Path(__file__).resolve().parents[1] / "whole" / "reformulation"
        if pid == "P0353":
            return names == ["existenceTest"] and (root / "TrainPair.lean").read_text(encoding="utf8") in src
        code, targets = switch_rows(
            " := WholeReference.model p\n" + (root / "review_P0512.lean").read_text(encoding="utf8") + "\n",
            ["effective"])
        return names == targets and src.endswith(code)
    return False


def attach(pid, fixed, src, log, names, work, *, binding=None):
    if pid not in SPECS or not _matches(pid, src, names):
        return
    if pid == "P0450" and [s.strip() for s in log.splitlines() if s.startswith("Pilot.Status.")] != [
            "Pilot.Status.different", "Pilot.Status.equivalent"]:
        return
    if pid == "P0353" and log.splitlines().count('"existence-separated"') != 1:
        return
    kind, detail = SPECS[pid]
    proof = semantic39.certify(pid, kind, src, log, names, detail=detail, binding=binding,
                               models=work if binding is None else None)
    if proof:
        fixed.update(semantic39=proof, semantic_gate_sha256=sha256(src.encode()).hexdigest(),
                     semantic_log_sha256=sha256(log.encode()).hexdigest(), semantic_targets=names)
        for k in interface35.BINDING:
            fixed.setdefault(k, proof[k])


def verify(pid, proof, fixed):
    return (pid in SPECS and proof.get("problem") == pid and proof.get("interface") == "default"
            and proof.get("audited") is True
            and (proof.get("kind"), proof.get("detail")) == SPECS[pid]
            and proof.get("theorems") == fixed.get("semantic_targets") and bool(proof.get("theorems"))
            and proof.get("source_sha256") == fixed.get("semantic_gate_sha256")
            and proof.get("audit_sha256") == fixed.get("semantic_log_sha256")
            and all(proof.get(k) == fixed.get(k) for k in interface35.BINDING))
