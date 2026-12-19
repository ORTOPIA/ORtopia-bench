"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0490'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0d76fa317149753a9cf774e63c7f3cec6affa2c778f9c7b7889d4604be0abb6a', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6eaf197d11ee5eb0e9eb956586c0877d5e4d7a4207c6c2b43437bf7f0b4e3294', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '91d310aa44e065fe4edca579b544d90c809662fca4a9f8f073e952f8c0fed91c', '86507a747f2e2c6008384cb34623a8bde2bbf5aaef815c20ab7a630b50f01300'),
    'real': ('P0490-MARKVEND-9679-BUTTERFINGER-20W', 'data_instances/real/P0490-MARKVEND-9679-BUTTERFINGER-20W/instance.json', '1548c7d84d406c2b356274f3ee4ad8d6fe92dbdb8249597a094beee352e25ad8', None),
}
REGISTERED = ('91d310aa44e065fe4edca579b544d90c809662fca4a9f8f073e952f8c0fed91c', '86507a747f2e2c6008384cb34623a8bde2bbf5aaef815c20ab7a630b50f01300')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

