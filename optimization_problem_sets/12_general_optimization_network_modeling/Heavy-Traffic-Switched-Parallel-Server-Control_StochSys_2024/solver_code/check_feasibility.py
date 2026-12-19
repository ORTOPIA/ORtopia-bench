"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0505'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'bc08c91eca763a4b2dc98dcd76c0480615620d434de546b15ea32ddf5764417a', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5c72de71f31dd9ec2c8322911e10f5e87d6ccb9edf45ed4db484c6460955f931', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '4151a0c388102fe97d7f9bd37063825af288be9b3a4fc2e953bd50a46c9d37cb', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '4ddd4dc98b914bc46570b7868a2092f4c4b6c58042d6bf2f3fb0b3bac3bd355d', None),
}
REGISTERED = ('71c15dd82fa291dca444c3df49fd64f5b3859ea5019099e81209c6b9e4e71c95', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

