"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0009'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0a2e9c11a85b8ba7718427e1f797b81658043ac8563995e9156a566d7fe806a0', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2d85854660b158afc5434bd9acb69919a0ff685381971636d449fa9d1fd739d3', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '70017215a5c167c3e1cb56926f7b8cf8c2d141aca538c0bfee7501e7d4643aad', None),
    'real': ('P0009-REAL45-R3', 'data_instances/real/P0009-REAL45-R3/instance.json', '56e598ebfc94e83a6461af7bce68bd727b3f2eebf3d6fa83aab000b0e13faee9', None),
}
REGISTERED = ('70017215a5c167c3e1cb56926f7b8cf8c2d141aca538c0bfee7501e7d4643aad', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

