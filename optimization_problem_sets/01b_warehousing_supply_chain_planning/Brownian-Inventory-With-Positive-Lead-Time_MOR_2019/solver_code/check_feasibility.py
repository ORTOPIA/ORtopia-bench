"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0531'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '1cf189f72053a21cfefba620622b01169396d769b1c28bc4a28fd2d243d88b3e', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '4411e0959bbfa5da1cec55df5453e8d3813595605746e40c16a0a1bdc55541bd', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '05f2b815c99d4c77af48d4fd016cc6260c6e47ac57c4a2c67e42f6ec0dc461b5', None),
    'real': ('III-07', 'data_instances/real/III-07/instance.json', 'a9403088aee721690249a09c4629c8cae19188c45f2855ade76c6e288a82052b', None),
}
REGISTERED = ('05f2b815c99d4c77af48d4fd016cc6260c6e47ac57c4a2c67e42f6ec0dc461b5', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

