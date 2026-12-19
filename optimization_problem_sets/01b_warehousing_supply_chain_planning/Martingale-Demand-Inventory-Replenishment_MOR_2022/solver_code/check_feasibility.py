"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0457'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'cc53c63be6b63425cb9779dd399936ed81dc3482b128f4d91b73f5dee7d2e2e9', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '61214a89096350663f674f8b3b87dc7f47f20d4dd959ae352141a93904e31f57', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', '9f9e0a353b6836e7ed4b7693731a5bb1d1e1390599286104e7c63e5125e7f35e', None),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', 'e04891a3ae9c8d2285305152a23bc3114f54f75d6d261449979bedef072dc547', None),
}
REGISTERED = ('9f9e0a353b6836e7ed4b7693731a5bb1d1e1390599286104e7c63e5125e7f35e', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

