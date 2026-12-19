"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0491'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c4922c631993a34f71e0e910191751d3031f507e0a19a06ab61bfbda2bc9c5f1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8c61f4c905a119adf54277ffa3bdeabcea4d26ce9a56dd7fb7fe00391441da6a', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'e3555831d35af2ac7d3d84b2ac4f572017385b45c66f22cc5fbe5e43f3c4036b', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'bd95d192064ef0b5fb8c4911b89de2c9092b8a523de9b50ef6dceeac8ab5435c', None),
}
REGISTERED = ('e3555831d35af2ac7d3d84b2ac4f572017385b45c66f22cc5fbe5e43f3c4036b', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

