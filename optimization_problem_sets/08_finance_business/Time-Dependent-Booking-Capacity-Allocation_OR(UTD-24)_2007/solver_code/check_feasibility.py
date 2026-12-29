"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0448'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'a12accc148ecff523f14ba6cd7acaf20ee3f9343cddd2c117b51e2f3b3e12470', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'c4b7e0a7bfa8fba49646385cca3122c93503155e3dbe1dd5969da97cb153bda0', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', '288096bfc38b22fb8de3eae101ed0c970b222c5446bb1a70993a6927c4754d1a', 'fb8ef6ebe331ea0fc9321f7faf90b03505498fabf7f3aa1f2c24b3a5a30e080b'),
    'real': ('uci_order_admission_20261207', 'data_instances/real/uci_order_admission_20261207/instance.json', '52fc4b9d3a5c9a211bcbf69f592ecc5fac3f52ae5b750c3e1e3500e456a80bef', None),
}
REGISTERED = ('288096bfc38b22fb8de3eae101ed0c970b222c5446bb1a70993a6927c4754d1a', 'fb8ef6ebe331ea0fc9321f7faf90b03505498fabf7f3aa1f2c24b3a5a30e080b')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

