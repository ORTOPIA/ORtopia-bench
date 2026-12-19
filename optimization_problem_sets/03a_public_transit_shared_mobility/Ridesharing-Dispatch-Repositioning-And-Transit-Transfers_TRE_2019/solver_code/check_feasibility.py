"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0495'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'db65ff397a71c199c706aa1cb50e724fd5602275e74dfcd8069fbea249d96bc8', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '2873416dc3affdc07fa2deef9004ccf02257f77a15bdeda8429d54a3d5a4ea75', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f010d6fb610e237beb0b940417a8657b641753d57a67444dbb34459bba22ee17', '40861157656e59b0dfed9f8dacfa6c67936532c2310aa040fe35b5f26cdb90c0'),
    'real': ('rideaustin_capmetro_20160813_evening_dispatch', 'data_instances/real/rideaustin_capmetro_20160813_evening_dispatch/instance.json', 'f3ac1c82beea62eee20436e24a8fc6ea78bab049ff56c8f7fbf3fc9d945b2908', None),
}
REGISTERED = ('f010d6fb610e237beb0b940417a8657b641753d57a67444dbb34459bba22ee17', '40861157656e59b0dfed9f8dacfa6c67936532c2310aa040fe35b5f26cdb90c0')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

