"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0041'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c47d7930006a82b58a7dd61c7d6674769f50cb692781aef645ed6411622ea89c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '27be97df319d905b3655ebda144c2e9732ea9f25407426f1193fcddcd0973db6', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '52986019866a685065749206b60a0295c361aee5aefb6bf454e190a48aab02a4', None),
    'real': ('P0041-SP-Pickup-Delivery', 'data_instances/real/P0041-SP-Pickup-Delivery/instance.json', 'fe32c737ec6f25d95707230c7b020f19cf31d7754aae5b539d63da7220ef13ad', None),
}
REGISTERED = ('52986019866a685065749206b60a0295c361aee5aefb6bf454e190a48aab02a4', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

