"""Supplementary live lemmas. Never return a graph verdict from a conditional result."""
import hashlib
from pathlib import Path
import re
import subprocess
import proof_limits
from whole import basis

# Names and signatures select templates only. Each file imports the just
# compiled definitions. A domain lemma is not an equivalence certificate.
TRIALS = (
    ("Price481", "Parameterized", ("unmetPrice", "followerCost", "responseOK", "compensation"),
     "eb113ab04d1e135f5155e7979357b2191f96dc53702cf6a76c5001ad267d562e", "response-cost-ranking"),
    ("Layers503", "Parameterized", ("layers", "takeSecond", "origin", "nextStation", "table"),
     "cde6df8f466bd5959acb23c1f67f7e86da4b8555cb156cab0ac65fb153cc43a3", "compressed-two-line-recurrence"),
    ("ArrivalHistory", "Submission", ("pathPrice", "salesThrough", "inverseSurvival", "processLaw"),
     "cffb7f9e25f9caf350131de1709d5746d07358d7f89defd458ae87f22b831b9a", "observable-history"),
    ("Tie498", "Submission", ("PrivateScalarPricing.Parameter", "PrivateScalarPricing.model"),
     "580197176451a39a1afd5aa8c2a312a24e4a2bac3682b8c5654f58080e278ba6", "tie-choice-only"),
    ("MenuProjection", "Parameterized", ("thetaGood", "badEffort", "hireBoth", "normalized"),
     "c3b6d65a0c30890842eac64f00520fe1488707c035464297c56802af2766be29", "menu-conditions-only"),
)

def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect(work, compiler, module):
    folder = Path(work)
    definition = folder / (module + ".lean")
    ref = folder / "WholeReference.lean"
    if module not in ("Submission", "Parameterized") or not ref.is_file() or not definition.is_file():
        return None
    reference = ref.read_bytes()
    for name, kind, fields, pin, scope in TRIALS:
        if kind != module or not all(field.encode() in reference for field in fields):
            continue
        if proof_limits.expired():
            return None
        try:
            src = Path(__file__).parent / "pair_proofs" / (name + ".lean")
            raw = src.read_bytes().replace(b"\r\n", b"\n")
            if digest(raw) != pin:
                continue
            text = raw.decode()
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", text)
            if not names or len(names) != len(set(names)):
                continue
            with proof_limits.attempt_window(95):
                log = basis.rows.run_lean(compiler, folder, ["-j1", "--stdin"], text)
                if "sorryAx" in log or "declaration uses 'sorry'" in log:
                    continue
                basis.rows.audit(log, names)
            if not proof_limits.expired():
                return dict(scoring=False, trial=name, scope=scope, theorems=names,
                            source_sha256=pin, audit_sha256=digest(log.encode()),
                            reference_sha256=digest(reference), compiled_sha256=digest(definition.read_bytes()))
        except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
            continue
    return None
