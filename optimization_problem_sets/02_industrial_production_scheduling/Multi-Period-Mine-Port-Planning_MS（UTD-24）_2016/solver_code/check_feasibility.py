"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0215'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a66f58a78de05210c026f75320ad7067ac318b3e73ab75583f226b6bf94b0192', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '61b64fb31de5f6bfec5f2c8384df4fd2475a88ca49b7474050499b27c2877c85', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '48c6670656fc66fb5a67f3cf165e809ecbd1a50908bcb8cf11ab8022914be46d', 'e5944e0550fe170eed9856c6f6f88cc7525abf810fc326bf6c073349651e502e'),
    'real': ('P0215-REAL45-R3', 'data_instances/real/P0215-REAL45-R3/instance.json', 'e197e5ab0af1ed8013044c513fa7399fe3cbcb037ea0d37f6828c5f37291e034', None),
}
REGISTERED = ('48c6670656fc66fb5a67f3cf165e809ecbd1a50908bcb8cf11ab8022914be46d', 'e5944e0550fe170eed9856c6f6f88cc7525abf810fc326bf6c073349651e502e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

