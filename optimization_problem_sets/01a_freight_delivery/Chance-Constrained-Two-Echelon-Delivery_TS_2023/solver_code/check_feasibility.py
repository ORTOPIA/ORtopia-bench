"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0463'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '456bd50ad4a27c49b7ad5c03c38316a9a4b996ea3998ea3311422ace3daaffe8', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7db97345a449c62cecc6c52c3b4031c0422af0b333e30b65f204f0fab7e6cebf', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '55c6109bf503e423283dbe0c95747f71e2b90265e43f07354d620bbe97dbb81c', '6e891c79d3003ce684da02e1fe1877014d4d85cc92b6e485c09bb520b23624f1'),
    'real': ('lockernyc_two_echelon', 'data_instances/real/lockernyc_two_echelon/instance.json', 'a994e2c7ff379eb73159a2aeec20b2ca193e91ad02bac29a8bfb733518522a62', None),
}
REGISTERED = ('55c6109bf503e423283dbe0c95747f71e2b90265e43f07354d620bbe97dbb81c', '6e891c79d3003ce684da02e1fe1877014d4d85cc92b6e485c09bb520b23624f1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

