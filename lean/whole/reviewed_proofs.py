"""Supplementary certificates. Scope metadata never constitutes evidence.

Each proof is elaborated in the current submission's Lean environment. The
unrestricted case must also type-check at the exact whole-graph statement.
"""
from pathlib import Path
import json
HERE = Path(__file__).with_name("reformulation")
REPLAY_FIRST = False


def prove(pid, compiler, work, prefix, gold, compiled, *, exact_only=False):
    from whole.effective_search import _replay, GOLD
    config = json.loads((HERE / "proof_scopes.json").read_text(encoding="utf8"))
    spec = config.get(pid)
    if not spec or (spec.get("trace") and not compiled.get("dispatch_trace")):
        return None
    decoded = spec.get("decoder") == "Visits.normalize"
    if spec["status"] == "equivalent" and spec.get("exact") is not True and not decoded:
        raise ValueError("An unrestricted certificate needs the whole-graph obligation")
    if exact_only and not (spec["status"] == "equivalent" and spec.get("exact") is True):
        return None
    name = spec["file"]
    if Path(name).name != name or not name.endswith(".lean"):
        raise ValueError("Unexpected proof file")
    fragment = (HERE / name).read_text(encoding="utf8")
    text = prefix + GOLD + gold + "\n" + fragment + "\n"
    names = ["effective", *spec.get("additional", [])]
    if spec["status"] == "equivalent" and spec.get("exact"):
        text += ("theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) "
                 "(submitted p) := effective p\n#print axioms reviewedBoth\n")
        names.append("reviewedBoth")
    elif decoded:
        text += """theorem normalizedBoth (p : GParam) : PlanGraph.Equivalent
    {gold p with observe := fun d x => Visits.normalize d ((gold p).observe d x)}
    {submitted p with observe := fun d x => Visits.normalize d ((submitted p).observe d x)}
    := effective p
#print axioms normalizedBoth
"""
        names.append("normalizedBoth")
    if spec["status"] == "conditional-equivalence":
        # Pointwise equality of the feasible sets, observations and objectives
        # does not compare minimization with maximization (e.g. P0027, P0058).
        # Check the current direction as part of every conditional certificate.
        text += """
theorem reviewedSense (p : GParam) : (gold p).sense = (submitted p).sense := by
  first | exact (effective p).1 | rfl
#print axioms reviewedSense
"""
        names.append("reviewedSense")
    _replay(compiler, work, text, names)
    # These conditional theorems decode the observation supplied by the
    # current model. Report the transformation along with its hypotheses.
    decoder = {"P0082": "Trace82.output", "P0506": "RegularVersion.output"}.get(pid)
    result = {**spec, "theorems": names, "proof": name}
    if decoder:
        result["decoder"] = decoder
    return result
