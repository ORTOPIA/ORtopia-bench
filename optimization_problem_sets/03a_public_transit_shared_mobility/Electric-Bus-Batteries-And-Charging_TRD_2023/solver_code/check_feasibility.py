"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0052'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ee156eb5067fe57093b7afca329eb1f640dad97d98fd3c75efd7aa3b04930f8d', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'bca3a7a5fe77b7676fe611b57698c4d8ace0de054e203362308fbe3ee4499ab5', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', 'a7a0243736d5d9cf1d466af4d5d747f7d4d129946ed26ee1a19f0d16e32452d5', None),
    'real': ('P0052-REAL45-R3', 'data_instances/real/P0052-REAL45-R3/instance.json', '53d945d9e2c3d35a07eb2224a6fbbf48ba95b55a36f0a993711382e7e2708d67', None),
}
REGISTERED = ('a7a0243736d5d9cf1d466af4d5d747f7d4d129946ed26ee1a19f0d16e32452d5', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

