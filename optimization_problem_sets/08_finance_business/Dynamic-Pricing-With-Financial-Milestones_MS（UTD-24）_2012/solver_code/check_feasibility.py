"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0486'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', '3fd2ede4aabcd9b59ec5f229fdca6acc9afc1b6c91942dc62d2c5f1578aeb830', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', '5d64c7b14bfa70eb1a815b821b9c7013c6c215df859fba3b2d921c3b232a343a', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', '97291a77e19cea03597312198c6d3c2b0b43d123de7f36b20e59cba5294a1fa1', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'e6595eb52db65f379de07437a9c88760eb7bbc4a7b5d12570f73264d318c4760', None),
}
REGISTERED = ('97291a77e19cea03597312198c6d3c2b0b43d123de7f36b20e59cba5294a1fa1', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

