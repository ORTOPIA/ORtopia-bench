"""Recompile P0486 from a pinned legacy input bundle and verify both graph statements."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ORIGINAL = "da6da5e218196d5d443f82f8ec190d9f84049b7be7142650a5e8ba338a2e6edb"
PINS = {
    "ModelJudge": "58ae8024092e81a989f5774be7ab914b73988e3f9268758932b4e31bc0d1988b",
    "PlanGraph": "c4608193d73efcbc01c61a89840c891ade29b12437b9615aaecbff704b62fa0e",
    "SourceKernel": "22589386a72e3fa7646f1cfa8fe6b83e5b8d88683a83f391a15e861708de6c58",
    "Source": "5202497451ebb42dd0a04ddd1e75fee2657031a9212af703dbb9ac692b8fe9f5",
    "Bound": "d931032ae2853489145e7ac13a0ebdcc20306f698cee1de9607bc3f11d040d96",
    "WholeReference": "ac3d7f3d6e9ec242ac04334a34efa68ac1ee31d076bc6efe861d7efb06d7215a",
    "Fragment": "66f6587cde399caa2f6ffcb92e4816c99a581b7a630a3e88dcb0838fe3ef125d",
}
LOCAL = {
    "Law.lean": "bc6c39f660244b6897add5e3151ca12fbdc6675f23944c647ee24adfcdb55e2e",
    "Bridge.lean": "fb9f3d69c7be02727e26ed1a10f4e7641b01ade8e8c57f36fc929d49274d190e",
    "target.txt": "9038433aad53e2c2a39faff73005e0939403149540041340e6b53bd21f8c1a0e",
}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
AUDIT = (
    "checkedSlots", "checkedRecovery", "checkedSourceGraph", "verified",
    "RailLaw486.process", "RailLaw486.accepted", "RailLaw486.domain",
    "RailLaw486.witness", "RailLaw486.noRow", "RailLaw486.allResidual",
    "RailLaw486.occurrence", "RailLaw486.namedStrict",
    "strictResult", "verifiedStrict486", "verifiedNamed486",
)
VERSION = "4.36.0-rc2"
COMMIT = "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, description):
    if not condition:
        raise ValueError(description)


def read_pinned(path, expected):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    require(digest(data) == expected, f"unexpected source digest for {path.name}")
    return data


def replace(data, old, new, count=1):
    before = old.encode()
    require(data.count(before) == count, f"compatibility rule mismatch for {old!r}")
    return data.replace(before, new.encode())


def prepare(legacy):
    modules = {n: read_pinned(legacy / (n + ".lean"), pin) for n, pin in PINS.items()}
    local = {n: read_pinned(HERE / n, pin) for n, pin in LOCAL.items()}
    # All reference definitions and the generated source terms stay byte-identical
    # after normalization of line endings. Only Mathlib imports move in the reference.
    for old, new in (
        ("Data.Real.EReal", "Data.EReal.Basic"),
        ("MeasureTheory.Integral.Bochner", "MeasureTheory.Integral.Bochner.Basic"),
        ("MeasureTheory.Constructions.BorelSpace.Real", "MeasureTheory.Measure.Stieltjes"),
    ):
        modules["WholeReference"] = replace(
            modules["WholeReference"], f"import Mathlib.{old}\n", f"import Mathlib.{new}\n"
        )
    modules["Fragment"] = replace(modules["Fragment"], "(div_le_iff hr)", "(div_le_iff₀ hr)")
    modules["SourceKernel"] = replace(
        modules["SourceKernel"], "simp [transform, List.mem_map, preservation]",
        "simp only [transform, List.forall_mem_map, preservation]", 2
    )
    modules["Law"] = local["Law.lean"]
    modules["Bridge"] = local["Bridge.lean"]
    target = local["target.txt"].decode().strip()
    named = target.replace("SourceKernel.executable", "SourceKernel.source").replace(
        "indexedSheet", "namedSheet"
    )
    require(named != target, "missing executable target")
    modules["Gate"] = (
        "import Bridge\nset_option autoImplicit false\n"
        f"theorem verifiedStrict486 : {target} := _root_.strictResult\n"
        f"theorem verifiedNamed486 : {named} := fun _ _ k => RailLaw486.namedStrict k\n"
        + "".join(f"#print axioms {name}\n" for name in AUDIT)
    ).encode()
    return modules


def audit(text):
    checked = {}
    for name in AUDIT:
        rows = re.findall(
            "'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            text
        )
        require(len(rows) == 1, f"missing or duplicate axiom report for {name}")
        terms = {x.strip() for x in rows[0].split(",") if x.strip()}
        require(terms <= ALLOWED, f"nonstandard axioms on {name}: {sorted(terms)}")
        checked[name] = sorted(terms)
    return checked


def build(legacy, work, mathlib, original=None, timeout=1800):
    start = time.monotonic()
    legacy, work, mathlib = (Path(p).resolve() for p in (legacy, work, mathlib))
    if original is not None:
        data = Path(original).read_bytes()
        require(digest(data) == ORIGINAL, "unexpected P0486 manuscript")
        row = json.loads(data)["formulas"][38]
        require((row["id"], row["kind"]) == ("c_cadlag", "constraint"), "row mismatch")
    modules = prepare(legacy)
    home = mathlib.parent
    lean = home / f"lean-{VERSION}-linux/bin/lean"
    paths = [mathlib / ".lake/build/lib/lean"]
    paths.extend(sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean")))
    require(lean.is_file() and paths[0].is_dir(), "missing Lean 4.36 or Mathlib installation")
    work.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix="P0486-", dir=work))
    env = dict(os.environ)
    env.update(LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join(map(str, [fresh, *paths])))
    version = subprocess.check_output(
        [str(lean), "--version"], env=env, cwd=fresh, text=True, timeout=30
    ).strip()
    require(VERSION in version and COMMIT in version, "unexpected Lean compiler")
    for name, code in modules.items():
        (fresh / (name + ".lean")).write_bytes(code)
        remaining = timeout - (time.monotonic() - start)
        require(remaining > 0, "build timeout")
        result = subprocess.run(
            [str(lean), "-j2", "-DmaxRecDepth=4500", "-o", name + ".olean", name + ".lean"],
            cwd=fresh, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=remaining
        )
        text = result.stdout.decode("utf-8", errors="replace")
        (fresh / (name + ".log")).write_bytes(result.stdout)
        require(
            result.returncode == 0 and (fresh / (name + ".olean")).is_file()
            and not re.search(r"(?i)\bsorry(?:Ax)?\b|error:", text),
            f"Lean rejected {name} in {fresh}: {text[-1400:]}"
        )
    checked = audit(text)
    receipt = {
        "problem": "P0486", "status": "verified", "claim": "different",
        "theorem": "strictResult", "target_sha256": LOCAL["target.txt"],
        "original_sha256": ORIGINAL, "original_rehashed": original is not None,
        "source_sha256": PINS["Source"], "legacy_lf_sha256": PINS,
        "compiled_sha256": {n: digest(code) for n, code in modules.items()},
        "proof_inputs": LOCAL, "compiler": version, "axioms": checked,
        "seconds": round(time.monotonic() - start, 3), "work": str(fresh),
    }
    (fresh / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("legacy", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--original", type=Path)
    parser.add_argument("--timeout", type=int, default=1800)
    args = parser.parse_args()
    try:
        print(json.dumps(build(**vars(args))))
    except (OSError, ValueError, subprocess.SubprocessError, KeyError, IndexError) as exc:
        print(f"P0486: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
