"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0084'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '21acb59103cc085c4d2fceb5b5a4cce2b53f18322b768bad779b647f65bb0705', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'cefcc30162a2c45f98ab7ce819460e488fdad6f4b1125a0e88ebf60f3ad8c958', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7e9fc7a97a65f95b927f5d3846e6ef389a0c0470aad57ab4e7fef449c1103bc5', 'f6028629ae5cb9a55efc0e038b54d676375a1f7648e9de8ac62bf7b77d3dca3e'),
    'real': ('P0084-REAL45-R3', 'data_instances/real/P0084-REAL45-R3/instance.json', '478328424bae1e68625c6f47052ccb42516102c85eeab167501ee18d0889f603', None),
}
REGISTERED = ('7e9fc7a97a65f95b927f5d3846e6ef389a0c0470aad57ab4e7fef449c1103bc5', 'f6028629ae5cb9a55efc0e038b54d676375a1f7648e9de8ac62bf7b77d3dca3e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

