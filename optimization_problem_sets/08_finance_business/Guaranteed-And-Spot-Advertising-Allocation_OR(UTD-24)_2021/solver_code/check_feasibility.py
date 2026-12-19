"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0454'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f0926d3c89c42f4334d4c03067da1fc248388ac715f04f7da3589a30fa05f21c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e4c9e0a499e4c9506b182f18e7fffc3416d8b68fdcb71f6052719688ce8eb756', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '700cb63d6004cf0c03f8ce03c7e1b62958c3b661a5a1160d4071110d204b6ed9', '120dce063392448e38c48a73295b69c6ec1ef75a3192a4aaa924e2dc8a5591e9'),
    'real': ('criteo_ad_delivery', 'data_instances/real/criteo_ad_delivery/instance.json', '5a6bb6a432be0ba13d100ae6e6e0a76042e80b5bed06884c0e10d8f6adb7d41c', None),
}
REGISTERED = ('700cb63d6004cf0c03f8ce03c7e1b62958c3b661a5a1160d4071110d204b6ed9', '120dce063392448e38c48a73295b69c6ec1ef75a3192a4aaa924e2dc8a5591e9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

