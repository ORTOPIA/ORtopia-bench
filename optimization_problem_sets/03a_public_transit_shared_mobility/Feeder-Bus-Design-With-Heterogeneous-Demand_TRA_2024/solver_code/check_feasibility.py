"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0528'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '225c978833eab214f535fd811dc8471c35abf69db14d35b0934b6f2f8641b515', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'a3e488d97cc3f659f2da6acdee34b8d67559fba4897edc86d46becd778430dc8', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'c8d26ef740d831f2c10a1a535b986f3d4dfaff95168e034a5f6bf16af9feb68f', None),
    'real': ('III-04', 'data_instances/real/III-04/instance.json', 'a4a9ed8500f14eba220c73f682f1371a167c41554cdd476f9d5b9df0f55218ef', None),
}
REGISTERED = ('c8d26ef740d831f2c10a1a535b986f3d4dfaff95168e034a5f6bf16af9feb68f', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))
