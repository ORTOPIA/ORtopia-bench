"""Mathematical-domain certificates are separate from the raw operator graph.

The candidate cannot choose the interpretation. Only audited proofs about
the exact submitted model on the reference mathematics may authorize a pass.
"""
from . import interface35, semantic32, verdict32


def evidence(r):
    if r.get("stage") != "lean" or r.get("variants") is not None:
        return None
    if r.get("real_specialization"):
        from . import real36
        if real36.certified(r):
            return dict(certified=True, scope="standard-real-arithmetic", evidence="real_specialization",
                        condition="Ordinary real arithmetic, including all specified integral decisions.",
                        theorem="Real36.allModels")
    pid = r.get("problem")
    check = r.get("semantic_check")
    if (not check or not verdict32._live(check, r) or not interface35._bound(r, check)
            or not interface35._audit_chain(check)):
        return None
    if r.get("interface") == "r20":
        if pid == "P0190":
            from . import traffic36
            return traffic36.classify(r)
        return None
    if r.get("interface") != "default" or check.get("scope") != semantic32._SCOPE.get(pid):
        return None
    if check["scope"] == "standard-interpretation":
        from . import standard36
        if standard36.verified(pid, check):
            kind = "almost-sure-process" if pid in ("P0506", "P0517") else "standard-operators"
            return dict(certified=True, scope=kind, evidence="semantic_check",
                        condition=semantic32._MEANING[pid], theorem="R15.standard36")
    if check["scope"] == "domain-restricted":
        from . import domain36
        info = domain36.classify(r)
        if info and not info["certified"]:
            from . import separation37
            separation = separation37.classify(pid, check, info)
            if separation:
                return separation
        if info:
            return dict(info, evidence="semantic_check")
    return None
