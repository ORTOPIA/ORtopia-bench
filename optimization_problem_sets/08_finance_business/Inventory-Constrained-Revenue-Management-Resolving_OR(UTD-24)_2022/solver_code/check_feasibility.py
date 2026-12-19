"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0515'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'db2c4b2c8de57069f97774e300102310f8e7efde6d7328f59dcae0d3b0ee3498', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '26b43ace6f69c7e22a6c8e0daac4e764c4a1f7dd20171b542d402964cbec2904', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '003af0706e1f12d7501b12fe52ce44ee688af908876cfb320ea883eda19bd0ea', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'cba326f162dcaa775a8bd20e56459061b1299f397b47f9597ab6644d235fe98e', None),
}
REGISTERED = ('003af0706e1f12d7501b12fe52ce44ee688af908876cfb320ea883eda19bd0ea', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

