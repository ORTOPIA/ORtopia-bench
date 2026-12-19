"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0478'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '660681b33a3a0e556faa1e8ff519b0083b9c65cd93c47f685ac92c0403be7a56', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'dde6ac1e67b5fc9728bf020d2a6a0535f0b9badab89eb011cf0b731b9bfd3d0c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f2fac46fe97df7e4cb7f63c95c07bb8dcf96c39a8b8f94b304dfec7741f1ee92', '0700c73dfc11f75f80c2f1a8c4ca1991972bb385a9cae3d51a1eb7da9901b43e'),
    'real': ('P0478-Geo047A-integrated-track-v2', 'data_instances/real/P0478-Geo047A-integrated-track-v2/instance.json', '28bb06d9356f226ea2b5bcfc9846ebdb5651c096b0e72ac2399865dba91790da', None),
}
REGISTERED = ('f2fac46fe97df7e4cb7f63c95c07bb8dcf96c39a8b8f94b304dfec7741f1ee92', '0700c73dfc11f75f80c2f1a8c4ca1991972bb385a9cae3d51a1eb7da9901b43e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

