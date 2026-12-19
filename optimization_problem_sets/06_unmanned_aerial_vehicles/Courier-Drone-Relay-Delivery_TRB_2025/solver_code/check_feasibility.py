"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0010'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd566fbe1fe31a6106c0407986236b3de85411de932ed72b4624537d403c42724', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '85c94c5bda6ecde600eb404a36cb40ad4384785a2ce96933f271c5cfe7e1eb3e', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a4ba8575103d79a1d0e81372d287cd1de87fb9fe823de07987b6229d8bdc15c4', 'a08d890a76d0d9d4876bac5b0957d197c9715dacd224a3ba0cc7d478a674c9d9'),
    'real': ('P0010-Meituan-courier-drone-relays', 'data_instances/real/P0010-Meituan-courier-drone-relays/instance.json', '4fdd798a8260a863c14487c1dccf0f9a615d32ea7937c6d3be508280e4782215', None),
}
REGISTERED = ('a4ba8575103d79a1d0e81372d287cd1de87fb9fe823de07987b6229d8bdc15c4', 'a08d890a76d0d9d4876bac5b0957d197c9715dacd224a3ba0cc7d478a674c9d9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

