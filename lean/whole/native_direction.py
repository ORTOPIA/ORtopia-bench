"""Check the objective-direction obligation against the actual bound Lean reference."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import tempfile

from . import basis, general_kernel


def verify(pid, folder, direction, lean):
    if direction not in ("min", "max"):
        raise ValueError("Expected an optimization direction")
    state = basis.binding(pid, folder)
    if state not in ("paper-reference", "pilot-reference"):
        return {"result": "reference-has-variants"}
    with tempfile.TemporaryDirectory(prefix="ortopia-direction-") as tmp:
        work = Path(tmp)
        common = general_kernel._core(
            lean, Path(os.getenv("RCO_WHOLE_CORE_CACHE", str(work / "core")))
        )
        for file in general_kernel.CORE:
            module = file.with_suffix(".olean").name
            shutil.copyfile(common / module, work / module)
        if state == "pilot-reference":
            basis.pilot.prepare_reference(pid, lean, work)
            compiler = basis.with_mathlib(lean) if pid == "P0411" else lean
            module, parameter, gold = (
                "Reference",
                "Contract.Parameter",
                "Contract.asModel p (Reference.model p)",
            )
        else:
            compiler = basis.native_runner(pid, lean, folder, work)
            module, parameter, gold = (
                "WholeReference",
                "WholeReference.Parameter",
                "WholeReference.model p",
            )
        for tested in (direction, "max" if direction == "min" else "min"):
            proposition = f"∀ p : {parameter}, ({gold}).sense = .{tested}"
            source = f"import {module}\ntheorem checkedSense : {proposition} := fun _ => rfl\n#print axioms checkedSense\n"
            try:
                output = basis.rows.run_lean(compiler, work, ["--stdin"], source)
            except ValueError as exc:
                if "type mismatch" in str(exc) or "rfl" in str(exc):
                    continue
                raise
            basis.rows.audit(output, ["checkedSense"])
            return {
                "result": "same" if tested == direction else "opposite",
                "reference": tested,
                "candidate": direction,
                "theorem": proposition,
                "proof_source_sha256": sha256(source.encode()).hexdigest(),
            }
    return {"result": "unresolved"}
