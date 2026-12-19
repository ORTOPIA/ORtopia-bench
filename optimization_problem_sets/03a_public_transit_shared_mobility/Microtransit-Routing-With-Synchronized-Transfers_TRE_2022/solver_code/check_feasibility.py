"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0112'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f5cb3ac0bd69b537ebe8b90ecbd0f0dd02178913916a72cbbafcc1a587ea7698', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '93ed7ca5c83b89616589ca14501220673f52e3c3cd5d55c04ad83d4bb9d2b817', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '1028c13a037e642e1268b3dfdf73ec100c9f003b296bf26bd35f8bd294624afc', '64fae458a6e5c27ee1f0d0a4a4a3838b97f042d88154943cc431803937e18d35'),
    'real': ('P0112-GIHP-M09-synchronized-routing', 'data_instances/real/P0112-GIHP-M09-synchronized-routing/instance.json', 'f9666b17c26075a50c556921cb01c1c7f6e526a7b98300d951e2a741aeea1e73', None),
}
REGISTERED = ('1028c13a037e642e1268b3dfdf73ec100c9f003b296bf26bd35f8bd294624afc', '64fae458a6e5c27ee1f0d0a4a4a3838b97f042d88154943cc431803937e18d35')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

