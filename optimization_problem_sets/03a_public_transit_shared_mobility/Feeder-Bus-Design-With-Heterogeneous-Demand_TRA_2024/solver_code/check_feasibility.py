"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0528'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ceb633265f017afa34029bca83b553a90bae41ac8f9e5a7257b638e6db676a81', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5f4520d31f44ef2e49a4940272350d76173b4f74a6d1c07140ba9a48f9b77cf0', None),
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

