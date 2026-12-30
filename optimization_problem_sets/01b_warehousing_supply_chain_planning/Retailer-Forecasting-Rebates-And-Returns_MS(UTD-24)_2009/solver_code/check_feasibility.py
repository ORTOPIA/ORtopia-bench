"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0471'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'f41145745851070628ce075b401853749f40f5a79992c411c7b546f18a031925', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '9be71562a050c780c5245fbe47571e837ae662d349625859c0ae0529bfc73c79', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', '9786f76901e307a1c279a24f73dbf59748089c403b986009c097da2ac2a4e574', None),
    'real': ('P0471-real-contract-network-v2', 'data_instances/real/P0471-real-contract-network-v2/instance.json', 'e0297bd141d4d0a199c4863c43d4e7e55ac45e28076e3009975e0b5f722563a6', None),
}
REGISTERED = ('9786f76901e307a1c279a24f73dbf59748089c403b986009c097da2ac2a4e574', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

