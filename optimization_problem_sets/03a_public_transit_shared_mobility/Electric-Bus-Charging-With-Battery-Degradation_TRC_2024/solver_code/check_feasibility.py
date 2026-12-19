"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0148'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '3af6c8875f4c7802320893f3ca1dd92d2b296772bb3b658325b333d8022d9833', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '9c9b2458b3229b2e08cb8dd3bf1d72f1b89228005a91bb0e5987ba3b249262cf', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'de2ee2e73fb4c8dc483ac6c0a1dc3940e9a8c3f2e060319944c56d3b18f68a4f', '824e637ccc87b8136742d052f455c3deade0a75ef9fc441b00f79a01c49e8140'),
    'real': ('I013', 'data_instances/real/I013/instance.json', 'b83976a45990499bc2bb6c7b3906a7de8ea413897bff03047733bd96c7e66efc', None),
}
REGISTERED = ('de2ee2e73fb4c8dc483ac6c0a1dc3940e9a8c3f2e060319944c56d3b18f68a4f', '824e637ccc87b8136742d052f455c3deade0a75ef9fc441b00f79a01c49e8140')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

