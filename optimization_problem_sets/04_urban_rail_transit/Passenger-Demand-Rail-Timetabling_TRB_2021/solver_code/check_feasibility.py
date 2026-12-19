"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0412'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd0e218dd451637703530e65da8f20a27fc2e2f375a0ae471b7711cbe2af1f953', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1be7f3538eb8ebb30a02181d246ddc937517a67fab86a61f6a87bd0878a10b96', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'e8e4029a90aa6534c91f05a6c611ce3fddfd540427d0128d16e6b6d08064df83', None),
    'real': ('P0412-Waterloo-Bank-Peak', 'data_instances/real/P0412-Waterloo-Bank-Peak/instance.json', '64ce6b36a426c27c64aa39f930ba6da5b58d46adf982afd8ee1db44eeddeb374', None),
}
REGISTERED = ('e8e4029a90aa6534c91f05a6c611ce3fddfd540427d0128d16e6b6d08064df83', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

