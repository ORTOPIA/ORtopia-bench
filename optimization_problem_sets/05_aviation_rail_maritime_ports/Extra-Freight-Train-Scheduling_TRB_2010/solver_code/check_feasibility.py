"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0416'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '2601f782b08072bc0abb730207f676f7975159e8212ec1ea182f077acd49931d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '853c36fb9bdc3ddc22f1ae9feaedfa7c93db2d5cbbd08b484b5abb846849c3b8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'e8170e6a29dd06f25486162344d956b37565a98c7acfd01c16295fa71c2117ea', 'a23aeb583b1eab8b392f27c57ec625c1a12e20bda6c1b565b4a5455305445dfd'),
    'real': ('P0416-REAL45-R3', 'data_instances/real/P0416-REAL45-R3/instance.json', 'f8b01d82682ab75f8031694a43267c40d0717cffbec90356b01e944c8aa24492', None),
}
REGISTERED = ('e8170e6a29dd06f25486162344d956b37565a98c7acfd01c16295fa71c2117ea', 'a23aeb583b1eab8b392f27c57ec625c1a12e20bda6c1b565b4a5455305445dfd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

