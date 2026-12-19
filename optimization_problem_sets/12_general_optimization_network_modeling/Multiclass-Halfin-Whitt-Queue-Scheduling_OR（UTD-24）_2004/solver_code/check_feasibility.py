"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0507'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'd91a4ba0cef63fb4a89eb40ac71d8d09acddf75117b46e8797b011a2f49fd913', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '7c0772d0b64a20e3f5501df99b58430f067520867016d066fa07e0aab4e1ccfa', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'faaa3e78c36533e05a58d6b3a28eae9781ec7e0566fd273b04673a537312d295', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'dcff5422d8912a4f368ec68b06bfb57f9874bf895b153d003f1235c681646be0', None),
}
REGISTERED = ('7f9366b3bca79bca511f86fc6a4074b936e660c66969a01426ac05a4eb638f7c', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

