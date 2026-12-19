"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0502'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '58e2a3b1023360cf008489c18109c5869d193ef90340ef8f51cd7b69bbb7237e', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'e7dde4093b2051663a76f91e6f5bf6c87a61455928fd6d2f82025812a826b690', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '5f890958dd792a54f4b28c5e41db39be3ca86e8c90d077727a16cf1ca753d63a', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'e9adc5caa7f3293f82829c84f9e3d6e514a02fdb1f5461607734be3d74202c76', None),
}
REGISTERED = ('5f890958dd792a54f4b28c5e41db39be3ca86e8c90d077727a16cf1ca753d63a', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

