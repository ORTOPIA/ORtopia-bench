"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0360'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'b46f56479de7d12012802132a241617fb7a8059ff2b51d1fa6eb38c023dc4613', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'cce76d827b5d2e446fd149f4d228563e5043fa421dd0f3cbd4b86935ef8bf59d', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'b4d33c2d307712506364a59bb22d0e96d7fd91ac2e3102a5b82c9badc934da46', None),
    'real': ('P0360-REAL45-R3', 'data_instances/real/P0360-REAL45-R3/instance.json', 'd87edf0d642e3874daf281bd646db90a42ebc36f56c175200326580c52fd692a', None),
}
REGISTERED = ('b4d33c2d307712506364a59bb22d0e96d7fd91ac2e3102a5b82c9badc934da46', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

