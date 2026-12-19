"""Run the independently packaged problem implementation."""
from pathlib import Path
import subprocess
import sys

if __name__=="__main__":
    entry=Path(__file__).resolve().parent/"source"/'05_solver.py'
    if not any(arg=="--time-limit" or arg.startswith("--time-limit=") for arg in sys.argv[1:]):
        sys.argv.extend(["--time-limit","3600"])
    raise SystemExit(subprocess.call([sys.executable,"-B",str(entry),*sys.argv[1:]]))
