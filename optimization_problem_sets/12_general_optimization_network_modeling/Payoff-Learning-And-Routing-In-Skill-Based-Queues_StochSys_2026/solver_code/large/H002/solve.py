"""Emit the public paired-routing policy for P0468 H002."""
import argparse
import json
from pathlib import Path
from branch468 import paired_policy


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    policy = paired_policy(json.loads(args.instance.read_bytes()))
    args.output.write_text(json.dumps({"decisions": policy}) + "\n", encoding="utf8")
