"""Check the unrestricted operator graph and the real graph independently.

All size indices of the supported contract stay universally quantified.
The second goal fixes the arithmetic instances, not the feasible plans.
"""
import hashlib
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis

# Audited arithmetic domains. Contract identity only selects a proof attempt.
SUBTRACTION_LAWS = "e4ac2cada505161b454d50273e88627c688aa63e229bbb76347f116b0c4635b5"
FOUR_SIZES = "652adab18da0bcb4f308b30ba06fe5115d1ec36e4b36b99fc2927230f10140c0"
TRIALS = {
    "e75926f68073a5c3adb28f120b995347219a6a2db235c046edc16adbc300c9bc":
        ("RealBalance", "RateBalance.operatorGap", "RateBalance.realGraph",
         "cb1342ef2c2bf15d7ca25b426dab495187fbd881d8faa0c903b01a54dabae25e",
         "3e1052bda87a40d490c0f7161e1251b0588e8a4949d3cf66eb1f1b4c37f38397"),
    FOUR_SIZES:
        ("RealGroups", "GroupWeights.operatorGap", "GroupWeights.realGraph",
         "4a3e474faa3945f3f66145723d8c9ad328bffcc0b999e16be72504033f91227d",
         "4d2e7c28fd94bf42babaa5b01c823b015cd03338ec163eb473c974ae222172d3"),
    SUBTRACTION_LAWS:
        ("RealLabels", "RuleLabels.strictGraph", "RuleLabels.realGraph",
         "fd5d775916ad24b2dca083321efe885055059d219b0602caeb471920b5533eb0",
         "ea6a27954bd9dfbd1304343c0d6b2309c27b7e076b620915126522ef3e6c29dc"),
    "8894d8d7dd4762faa14bf77f8f1f166715b313a555969ec69059270d53369daf":
        ("RealRoutes", "Cargo7.strictP0007", "Cargo7.realP0007",
         "aed4207c0e4d2c3e06ef4e6d9388fc1916eb28bd50e2e4066d2ccf3f584ebd26",
         "7c6c956cb0b08a2556bc464662b866070bacc687e38d289cd551c91c80a120e8"),
    "39a80a4aaa2c95c5ed7501e83f261e41cdf4fa171e106c8ac9dfc98122cdc681":
        ("RealBins", "Bin29.strictP0029", "Bin29.realP0029",
         "b23c9b6a16c8bf4be16e28125c0aa1b015ab3a5a37e5c981f8801f7e8c55d90c",
         "c41927129e022fd4022a345dcc549bb2acea1aac4d9ad8dcf2c33dca7ec431ea")
}
PILOT = "820f6f6c90b7e615f02e58aec0bd2283b1b1d09fa02ac3f8ebd3bb00d983753d"
FILES = ("Contract.lean", "Reference.lean", "Submission.lean", "Pilot.lean")
GATE = """
theorem checkedOperators : ¬ ∀ p : GParam, PlanGraph.Equivalent
    (Contract.asModel p (Reference.model p)) (submitted p) := STRICT
theorem checkedRealGraph (INDICES : Nat) :
    let p : GParam :=
      ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance⟩, PARAMETERS⟩
    PlanGraph.Equivalent (Contract.asModel p (Reference.model p)) (submitted p) :=
  REAL INDICES
#print axioms checkedOperators
#print axioms checkedRealGraph
"""


def digest(b):
    return hashlib.sha256(b).hexdigest()


def build(binding):
    trial = TRIALS.get(binding.get("Contract.lean"))
    if not trial or binding.get("Pilot.lean") != PILOT or binding.get("Reference.lean") != trial[4]:
        return None
    name, strict, real, pin, _ = trial
    raw = (Path(__file__).parent / "pair_proofs" / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
    if digest(raw) != pin:
        return None
    sizes = "i j k l" if binding["Contract.lean"] == FOUR_SIZES else "i j k"
    parameters = ", ".join(sizes.split())
    if binding["Contract.lean"] == SUBTRACTION_LAWS:
        parameters += ", (fun _ _ => sub_nonpos), (fun _ _ => sub_nonneg)"
    gate = GATE.replace("INDICES", sizes).replace("PARAMETERS", parameters)
    src = raw.decode() + gate.replace("STRICT", strict).replace("REAL", real)
    names = re.findall(r"(?m)^#print axioms ([\w.]+)$", src)
    return src, dict(trial=name, proof_sha256=pin, gate_sha256=digest(src.encode()),
                     theorems=names, binding=binding, criterion="PlanGraph.Equivalent")


def attempt(pid, work, compiler):
    try:
        binding = {n: digest((work / n).read_bytes()) for n in FILES}
        attempt = build(binding)
        if not attempt or proof_limits.expired():
            return None
        src, proof = attempt
        runner = compiler if isinstance(compiler, basis.rows.LeanWithImports) else basis.with_mathlib(compiler)
        with proof_limits.attempt_window(55):
            log = basis.rows.run_lean(runner, work, ["-j1", "--stdin"], src)
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                return None
            basis.rows.audit(log, proof["theorems"])
        if proof_limits.expired():
            return None
        proof["audit_sha256"] = digest(log.encode())
        return dict(problem=pid, stage="lean", criterion="lean-plan-1", whole="different",
                    scope="reference-only", strict_result="not-passed",
                    certificate="refutation-of-whole-equivalence", proof_route="pilot-operator-and-real",
                    strict_check=dict(proof, status="different", theorem="checkedOperators"),
                    numeric_graph=dict(proof, status="equivalent-real", theorem="checkedRealGraph"))
    except (ValueError, KeyError, OSError, RuntimeError, subprocess.TimeoutExpired):
        return None


def certified(r):
    if (r.get("stage") != "lean" or r.get("interface") != "default" or r.get("variants") is not None
            or r.get("proof_route") != "pilot-operator-and-real" or r.get("whole") != "different"):
        return False
    binding = r.get("pilot_binding") or {}
    if set(binding) != set(FILES) or not all(re.fullmatch("[0-9a-f]{64}", str(v)) for v in binding.values()):
        return False
    try:
        trial = build(binding)
    except (ValueError, OSError):
        return False
    if not trial:
        return False
    _, proof = trial
    audit = (r.get("numeric_graph") or {}).get("audit_sha256")
    if not re.fullmatch("[0-9a-f]{64}", str(audit)):
        return False
    proof["audit_sha256"] = audit
    return (r.get("numeric_graph") == dict(proof, status="equivalent-real", theorem="checkedRealGraph")
            and r.get("strict_check") == dict(proof, status="different", theorem="checkedOperators"))
