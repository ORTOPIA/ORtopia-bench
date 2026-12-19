"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0193'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '8d111009d07e0ac80ad5c203b3188196825732a4ef4ac56fa0e8f56fdc3b5281', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', '87fb30dbb14ef9219c0a4b3d887218067731f76202dc0833dff05c83b8ad88ee', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '71bd0302d75c9664a9ded1b50dae6707f95c4d7f216f7137909b1364acbf3527', '46d2fdd321773aa0bbf1b0ce75cbf1849da18e047fc2236b6cf6e174ab41ea73'),
    'real': ('P0193-SP-Friday-co-delivery', 'data_instances/real/P0193-SP-Friday-co-delivery/instance.json', 'cf90f851707cfa656cc2b2249a735231da1bea78633b35a57e8bc6a7faecbe97', None),
}
REGISTERED = ('71bd0302d75c9664a9ded1b50dae6707f95c4d7f216f7137909b1364acbf3527', '46d2fdd321773aa0bbf1b0ce75cbf1849da18e047fc2236b6cf6e174ab41ea73')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

