"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0520'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '68ca1a6445b6c42b1b2ff7c75d49c4f97529841ff3584a04138db62c836fe509', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd25399ce1be1f27a5e15cdedc539a70574422be1ad3aa8087a1609df024c5200', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'e5e316a47be6bd791df014e6ef00324486328a0dc1e230da2b5e984e26eb6730', None),
    'real': ('eia_new_england_20261208', 'data_instances/real/eia_new_england_20261208/instance.json', 'a77fdaec164b008aeaf3058b376085cc0eafc1edb0b8fcad0e7b31bdf7a017f1', None),
}
REGISTERED = ('e5e316a47be6bd791df014e6ef00324486328a0dc1e230da2b5e984e26eb6730', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

