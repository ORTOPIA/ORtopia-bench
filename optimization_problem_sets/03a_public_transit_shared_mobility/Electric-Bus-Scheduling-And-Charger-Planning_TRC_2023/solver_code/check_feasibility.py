"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0124'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'e89d76919820130ad1b9bdd4f9f0194ee9215f6dbfe7d9ed5e9c1337ea047bd0', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7e6f217cd1104fff98b823f861496be61596b1007080827745fd713641745720', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '95e8e21b3c3b10246cb6fbcc5c8231864411ae40582ca63cf172671b97f1d5c6', None),
    'real': ('P0124-REAL45-R3', 'data_instances/real/P0124-REAL45-R3/instance.json', '4c3851530d7f5eb5e703a91e12cee451dc572e168bff2fb0c424f86e475f455f', None),
}
REGISTERED = ('95e8e21b3c3b10246cb6fbcc5c8231864411ae40582ca63cf172671b97f1d5c6', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

