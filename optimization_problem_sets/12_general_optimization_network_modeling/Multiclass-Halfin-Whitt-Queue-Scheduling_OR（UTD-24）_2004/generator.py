"""Recreate one registered benchmark instance and its required input columns."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
METHODS = HERE / "solver_code" / "methods"
sys.path.insert(0, str(METHODS))


def generate(case, output):
    import inputs
    from registered_cases import CASES as registry
    if case not in registry:
        raise ValueError(f"Unknown registered case: {case}")
    tier, suffix = case.split("_")
    number = int(suffix)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    from shutil import copyfile
    base = HERE/"data_instances"/tier/f"I{number:03}"
    for name in ("base_instance.json", "base_reference.json"):
        if (base/name).resolve() != (output/name).resolve():
            copyfile(base/name, output/name)
    data = inputs.generate("08", case, output)
    text = json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    raw = text.replace("\n", "\r\n").encode("utf8")
    if hashlib.sha256(raw).hexdigest() != registry[case]["input_sha256"]:
        raise ValueError("Generated data differ from the registered inputs; check the NumPy version and data seeds.")
    target = output / "instance.json"
    target.write_bytes(raw)
    return target


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True, help="For example small_01, medium_04 or large_03.")
    cli.add_argument("--output", type=Path, required=True, help="Directory for the generated files.")
    args = cli.parse_args()
    print(generate(args.case, args.output))
