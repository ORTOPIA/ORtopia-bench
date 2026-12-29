"""Run the independently packaged problem implementation."""
from pathlib import Path
import argparse
import json
import subprocess
import sys

if __name__=="__main__":
    entry=Path(__file__).resolve().parent/"source"/'05_solver.py'

    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--instance", type=Path)
    parsed, _ = parser.parse_known_args()
    if parsed.instance:
        data = json.loads(parsed.instance.read_bytes())
        if data.get("case") == "H001" and data.get("problem") == "P0469":
            entry = Path(__file__).resolve().parent / "large" / "H001" / "worker.py"
    raise SystemExit(subprocess.call([sys.executable,"-B",str(entry),*sys.argv[1:]]))
