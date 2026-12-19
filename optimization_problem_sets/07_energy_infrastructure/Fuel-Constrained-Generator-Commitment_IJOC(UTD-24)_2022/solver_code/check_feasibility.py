"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0057'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '8b33de355cb5669a9fdf7fc8e55f779c1ff9a69e714a7ca97ff2ae22540a7cce', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '475acecbca75793889fab4fa81d39b34068c472eff12c21f738dcd0bdc23d291', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', '55300c9309858caf1326fdec61232be7a2051e0efc50c726ef8dce744072750e', None),
    'real': ('P0057-REAL45-R3', 'data_instances/real/P0057-REAL45-R3/instance.json', '977faa96332e58a83b52ad4fab558c11e1a7b659fe1126694f3ae26813b60039', None),
}
REGISTERED = ('55300c9309858caf1326fdec61232be7a2051e0efc50c726ef8dce744072750e', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

