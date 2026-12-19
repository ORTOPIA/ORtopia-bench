"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0167'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9d22ecf562c39570e9cd705e3d84a1ebcfa7f97761b3827577e9903e8c6c8725', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '7637205a9ad340ea8733ab1f2d0afe6d3938c4213b1f6b848d3d2066e292c8e6', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'acc95050d623037780193d3d92016842fae0e8d61c4b0117712159c0a6e1a572', None),
    'real': ('P0167-REAL45-R3', 'data_instances/real/P0167-REAL45-R3/instance.json', '2ee7d91baebbdc1148063ba0cd39e17ce050b29adffde8c14fa7d0fd7df8c2ba', None),
}
REGISTERED = ('acc95050d623037780193d3d92016842fae0e8d61c4b0117712159c0a6e1a572', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

