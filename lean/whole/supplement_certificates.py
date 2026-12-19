"""Replay a reviewed transcription only when the complete frozen formula document matches."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile

from . import basis, general_kernel

PROOFS = Path(__file__).resolve().parent / "supplement_proofs"
PROFILES = json.loads((PROOFS / "profiles.json").read_bytes())


def fingerprint(doc):
    # Ignore ordering in the symbol and formula registries and in declared uses.
    # Preserve LaTeX, quantifiers, semantic annotations, types and the objective.
    def ordered(rows):
        return sorted(rows, key=lambda row: row["id"])

    rows = [
        {**row, "uses": sorted(row["uses"])} if "uses" in row else row
        for row in doc["formulas"]
    ]
    data = dict(doc, formulas=ordered(rows), symbols=ordered(doc["symbols"]))
    encoded = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return sha256(encoded.encode()).hexdigest()


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify(pid, doc, folder, lean):
    profile = PROFILES.get(pid)
    if profile is None or fingerprint(doc) != profile["formulation"]:
        return None
    pilot = pid == "P0029"
    reference_dir = basis.pilot.EVALUATION / pid if pilot else folder / "lean"
    if digest(folder / "mathematical_model.tex") != profile["tex"] or any(
        digest(reference_dir / name) != expected for name, expected in profile["reference"].items()
    ):
        raise ValueError("Reviewed reference has changed")
    proof = PROOFS / (pid + ".lean")
    if digest(proof) != profile["proof"]:
        raise ValueError("Proof source differs from the reviewed transcription")
    review = profile.get("analysis")
    if review and digest(PROOFS / (pid + ".md")) != review:
        raise ValueError("Reviewed analytical argument has changed")
    with tempfile.TemporaryDirectory(prefix="or-supplement-") as tmp:
        work = Path(tmp)
        core = general_kernel._core(lean, Path(os.environ.get("RCO_WHOLE_CORE_CACHE", str(work / "core"))))
        for module in general_kernel.CORE:
            artifact = module.with_suffix(".olean").name
            shutil.copyfile(core / artifact, work / artifact)
        if pilot:
            basis.pilot.prepare_reference(pid, lean, work)
        else:
            basis.native_runner(pid, lean, folder, work)
        names = ["Supplemental." + name for name in profile["theorems"]]
        log = basis.rows.run_lean(basis.with_mathlib(lean), work, ["--stdin"], proof.read_text("utf8"))
        basis.rows.audit(log, names)
    cert = dict(scope=profile["scope"], theorems=names, proof_sha256=profile["proof"],
                reference=profile["reference"], reference_tex_sha256=profile["tex"],
                formulation_fingerprint=profile["formulation"])
    if review:
        return dict(whole="not-graded", stage="lean-local-analytic-review", reason=profile["reason"],
                    mathematical_review=dict(whole=profile["verdict"], method="local-analytic-proof",
                                             proof_sha256=review, proof_file=pid + ".md"), certificate=cert)
    return dict(whole=profile["verdict"], stage="lean-supplement-certificate",
                reason=profile["reason"], certificate=cert)
