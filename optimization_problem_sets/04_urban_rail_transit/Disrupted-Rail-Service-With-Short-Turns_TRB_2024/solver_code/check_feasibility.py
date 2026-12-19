"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0092'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '3bd37ffcd6cb77e5b7bc065296dff6d0ee59dd11a870edc58e485f7198fe3ec2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e8a69ccab3fd687ef0849c683b06dac913563460cd9bfdc129057b992ec8cf77', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', 'f1cad4d4c7f854142a6a4437c9de1101f89e753f47b53a9e4c736356e60b5ec6', None),
    'real': ('P0092-I-TFL-VICTORIA-OXFORDCIRCUS-20231002', 'data_instances/real/P0092-I-TFL-VICTORIA-OXFORDCIRCUS-20231002/instance.json', '250643595fa7f2a6690edf5f462f428a07f34bf67700f4b63510057fbeaf08f1', None),
}
REGISTERED = ('f1cad4d4c7f854142a6a4437c9de1101f89e753f47b53a9e4c736356e60b5ec6', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

