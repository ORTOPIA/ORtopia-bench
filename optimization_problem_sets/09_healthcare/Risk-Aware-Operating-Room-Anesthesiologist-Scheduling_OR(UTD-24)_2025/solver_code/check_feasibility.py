"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0087'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '87e8ff1bafb63f3db1127f3ecf8aa101fd9c38d0d3bd1615751bc7dcde288877', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '53dec5c2f5f3c2ff3d0e10ca4365c76e03d0241d74bd99721da0d578c9dfa540', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5f56101e9f33b82304e387bd9b5e5464e045a9f03787e676ba1959bc1d311d40', 'f5d8ec572df3cc3744d16d8101398db38da5bc620c2e0d41a5f14c3f59370be9'),
    'real': ('P0087-Seoul-Room-Scheduling', 'data_instances/real/P0087-Seoul-Room-Scheduling/instance.json', '1922f2f43572d7a98f99567e43c27ce5b96319aa8ac4fb5373abd1a20064d041', None),
}
REGISTERED = ('5f56101e9f33b82304e387bd9b5e5464e045a9f03787e676ba1959bc1d311d40', 'f5d8ec572df3cc3744d16d8101398db38da5bc620c2e0d41a5f14c3f59370be9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

