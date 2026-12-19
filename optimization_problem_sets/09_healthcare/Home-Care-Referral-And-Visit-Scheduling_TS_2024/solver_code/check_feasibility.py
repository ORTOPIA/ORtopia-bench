"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0452'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6af8fc0c74fcc780e1ccd752cfc952fd2b31d948b673ce245c9890951f37e7a4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '74d7be2bd267c05a67e917fcc05654c96cc031bdfa56da15b19725236709c8a2', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', '250750e4061d9bcb246c474950b697530bca8ff9deb54d44ffeebfc8319a7461', None),
    'real': ('P0452-UPPSALA-HOME-VISITS', 'data_instances/real/P0452-UPPSALA-HOME-VISITS/instance.json', '14f7959b9d11f00f32e4eeb7900c9b1d7cee568d33f825dbcd69051edaa042ba', None),
}
REGISTERED = ('250750e4061d9bcb246c474950b697530bca8ff9deb54d44ffeebfc8319a7461', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

