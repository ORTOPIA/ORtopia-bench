"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0450'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '1c1f7f3f2670529aa848b83f9cc6f7d1ef0cc4d663f01024bcc8be7cf5ca8884', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '4de61040abd25462ebd21611add542ec3cf8d176effa3895b759310cedafbeaa', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', 'd725a6d24ea92c7e78d3332fcd2047eaa0976601dd73d2fcf67de6ec5fc9fe75', '5fe12f74d481fa9a2dfc152ea8403c5c21a15e4f7bd5d0503f22bf380d193358'),
    'real': ('bts_alaska_banks_20261208', 'data_instances/real/bts_alaska_banks_20261208/instance.json', 'c58942356b2e5a53f460e0c225946fd7a94cf305aefce6d35417e05f7e7dd7c2', None),
}
REGISTERED = ('d725a6d24ea92c7e78d3332fcd2047eaa0976601dd73d2fcf67de6ec5fc9fe75', '5fe12f74d481fa9a2dfc152ea8403c5c21a15e4f7bd5d0503f22bf380d193358')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

