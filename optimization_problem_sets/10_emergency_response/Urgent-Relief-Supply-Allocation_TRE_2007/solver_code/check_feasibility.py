"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0310'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd28e022dab06ffaf903f8ba70ea206353384d2187bca48cbfc8fb5d2908ff204', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '84ad0205c7b7467e53b8d25c563ad7ff652b1dabc812da876e7ec70cc2b07aea', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'a8badbdc8b7f355301d5204130151ff62efe76746b4df957769816fd628c23dc', None),
    'real': ('P0310-Tainan-shelter-stock-allocation', 'data_instances/real/P0310-Tainan-shelter-stock-allocation/instance.json', '511cbd4ae034a385bfd90abc4ac67e0c05aa27159d3dc2d4aa344fae613f3baf', None),
}
REGISTERED = ('a8badbdc8b7f355301d5204130151ff62efe76746b4df957769816fd628c23dc', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

