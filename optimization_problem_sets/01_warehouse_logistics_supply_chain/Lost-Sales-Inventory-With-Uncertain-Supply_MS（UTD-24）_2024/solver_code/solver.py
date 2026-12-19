"""Run the independently packaged problem implementation."""
from pathlib import Path
import subprocess
import sys

if __name__=="__main__":
    entry=Path(__file__).resolve().parent/"source"/'05_solver.py'
    raise SystemExit(subprocess.call([sys.executable,"-B",str(entry),*sys.argv[1:]]))
