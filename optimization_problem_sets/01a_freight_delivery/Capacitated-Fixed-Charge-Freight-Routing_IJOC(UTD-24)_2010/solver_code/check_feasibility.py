"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0007'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', '70640a2d464aadba3f61ae3cab38c070fc2ec54418a555d8df218b63bde44e88', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8194ef45c788b1774a778e980cffac1fafa9b3e7e8d67502db3983ea854e5bff', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', '96fee1b3aa9d566386f8c7092e35fc3bd578a65cb7a8ae649a05b429642b0444', '6f747796e528e9da8130c61bc6e7d575aa296448a12d7e2a8e992b003fdfc4d6'),
    'real': ('P0007-REAL45-R3', 'data_instances/real/P0007-REAL45-R3/instance.json', 'd9a37a9e9f0169e24397b581b6e699f7b5638983642d8ff06e1458626753d3ec', None),
}
REGISTERED = ('96fee1b3aa9d566386f8c7092e35fc3bd578a65cb7a8ae649a05b429642b0444', '6f747796e528e9da8130c61bc6e7d575aa296448a12d7e2a8e992b003fdfc4d6')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

