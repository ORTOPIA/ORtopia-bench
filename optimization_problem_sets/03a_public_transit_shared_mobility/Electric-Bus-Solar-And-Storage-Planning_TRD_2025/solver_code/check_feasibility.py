"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0173'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5960d4fcc66ebb000eb62c3e02a08fbd0d0d3d50b2543aa03e01a7fed6135f50', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '9dda6f99113ab50a0e4cdc637dc45434a18030a8e06be0fe153d4951055749f5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'dceb8c9944fd807c12204d871601ac5c15632d06a46352d21a153993781a1549', '1e6368a631d87eeac1644614fbf2f262f626248b475e27b522c23ffdc3472966'),
    'real': ('I011', 'data_instances/real/I011/instance.json', '5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688', None),
}
REGISTERED = ('dceb8c9944fd807c12204d871601ac5c15632d06a46352d21a153993781a1549', '1e6368a631d87eeac1644614fbf2f262f626248b475e27b522c23ffdc3472966')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

