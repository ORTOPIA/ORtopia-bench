"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0533'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '828d2eec39a59f24c8853cd66b852de1590555f9e73994ca016e993522e1ac85', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '708b72478ab312fa8d028960976eac1b92584c6c5e71898c2549e1732d87f91a', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'aab37f4196aef6bff14701c820f176a497e8e467534970a07449498fc3df83b1', None),
    'real': ('III-09', 'data_instances/real/III-09/instance.json', '5e60f2f36667ec796b891c0a49e68def934a7f74e890a06f2f58441d103cd782', None),
}
REGISTERED = ('aab37f4196aef6bff14701c820f176a497e8e467534970a07449498fc3df83b1', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

