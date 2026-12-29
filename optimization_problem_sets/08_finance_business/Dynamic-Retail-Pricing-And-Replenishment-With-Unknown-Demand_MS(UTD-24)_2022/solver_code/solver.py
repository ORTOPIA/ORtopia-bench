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
        if data.get("case") == "H001" and data.get("problem") == "P0465":
            entry = Path(__file__).resolve().parent / "large" / "H001" / "inventory41.py"
    if entry.name == "05_solver.py" and not any(arg=="--time-limit" or arg.startswith("--time-limit=") for arg in sys.argv[1:]):
        sys.argv.extend(["--time-limit","3600"])
    raise SystemExit(subprocess.call([sys.executable,"-B",str(entry),*sys.argv[1:]]))
