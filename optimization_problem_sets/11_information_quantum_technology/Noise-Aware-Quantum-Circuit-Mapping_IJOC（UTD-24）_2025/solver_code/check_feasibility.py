"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0049'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '3acfe69ea825c77eb459878467d48b9a4edb9ab92b0a4c263d28bd1763064f44', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '699348537b40b0573ca50058227aa625dd24c2b3173d5503f92be539580f8e36', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '948962841944136f1fb70a7ca5c71f6a62e464c3f2e54d7ee954759c58df70a5', '95e0e7d45cd7b8cb6f9c66d8753e4d2003c2f48256e8bdbf496b39d98a487573'),
    'real': ('P0049-REAL45-R3', 'data_instances/real/P0049-REAL45-R3/instance.json', '73ccdd8a2fbfe328f77f035114e8f8b3799d601fdbc7419e057f075e824aacef', None),
}
REGISTERED = ('948962841944136f1fb70a7ca5c71f6a62e464c3f2e54d7ee954759c58df70a5', '95e0e7d45cd7b8cb6f9c66d8753e4d2003c2f48256e8bdbf496b39d98a487573')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

