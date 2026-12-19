"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0499'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9312e57198daa2452f5ab3ef1775087e761270b07725f234e3fcbbabb83d9be5', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7ed4f00b4d3238e15ecc1f42b1a95442f30cff257e910c573ba034a959775bd7', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a31c01b210c562250d8e2c2158957d38103d5cffc837eb10989749df13b40fe4', '3bd73dbf27197c483dc3743d6463082ba08229524870c9f0cf00b6ee3400d61b'),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', '72e2c5b524c049072f9385b1dac60876fe24cac3d9d77e7c568868cfa5755bc5', None),
}
REGISTERED = ('a31c01b210c562250d8e2c2158957d38103d5cffc837eb10989749df13b40fe4', '3bd73dbf27197c483dc3743d6463082ba08229524870c9f0cf00b6ee3400d61b')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

