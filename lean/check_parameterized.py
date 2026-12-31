"""Check a family of user models without treating undeclared data as decisions."""
import argparse
import json
import os
from pathlib import Path

from whole import parameterized


def load_document(path):
    def unique(items):
        out = dict(items)
        if len(out) != len(items):
            raise ValueError("Duplicate object key in parameterized model")
        return out
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("problem")
    p.add_argument("model", type=Path)
    p.add_argument("--out", required=True, type=Path, help="New output directory")
    p.add_argument("--lean", default=os.getenv("LEAN_BIN", "lean"))
    p.add_argument("--compare-public", action="store_true",
                   help="Also elaborate the all-feasible public comparison statement, without proving it")
    args = p.parse_args()
    model = load_document(args.model)
    parameterized.validate(args.problem, model)
    args.out.mkdir(parents=True, exist_ok=False)
    audit = parameterized.check(args.problem, model, args.out, lean=args.lean,
                                cache=os.getenv("RCO_WHOLE_CORE_CACHE") or args.out / "cache",
                                compare_public=args.compare_public)
    print(json.dumps({"stage":audit["stage"],"scoring":False,
                      "public_pair_obligation":audit["public_pair_obligation"],
                      "audit":str(args.out / "parameter-audit.json")}))


if __name__ == "__main__":
    main()
