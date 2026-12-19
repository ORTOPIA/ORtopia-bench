"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0019'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0fa556e90f1e094eb57423094d249c74a9b80665bb7dfdfd2e1b061df0b3a2a0', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '8e52f1aca29ca91c7536dcfc9da2994cb5e2f473a19ebb57359a2e3a2d167e1d', None),
    'large': ('H001-pathwise', 'data_instances/large/H001-pathwise/instance.json', 'b2555fd095a35bbd8a16010583b562f2de713bf2e0ccf6d06a16bf5601493ffa', 'eee84bc6552ab693fc34ceb392a0ae58a7ba6aa39883a8d4598a1b0df62c921f'),
    'real': ('P0019-REAL45-R3', 'data_instances/real/P0019-REAL45-R3/instance.json', '2233828bfa19280251d5d0b77ace03025cc0c253206aa472dffde2998e02be07', None),
}
REGISTERED = ('44d1d250a8e10f9d82637ffa40c77dc9182316c9fd604f046f831cde67c0e14f', 'fae70ac54dac2f3be8cc4e48b2673c9c1525e3aaecc6ec008fb49f2a49c484dc')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

