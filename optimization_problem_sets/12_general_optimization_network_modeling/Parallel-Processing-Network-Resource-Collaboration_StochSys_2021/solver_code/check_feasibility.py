"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0504'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5384c6b7b04e693210c60fd62b19a8274fb0e34e8354112a214f00407b2c3e98', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '51dc4497c11fbe012e450525b2bc82473c0d540584e0226adb1553ad13ecca67', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '0e0586f8c023544b37144a8205c138efe00b0f4fb97e72c0edaba6034e3676d1', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '4830f1d06886ae54ac9a9bf46b180e362ede3b244a56ccc906ea467cbdf96667', None),
}
REGISTERED = ('2002f28a6dbbe16a9bcaa2a08ec77ea43c8795f53688e09ddb140568f951927b', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

