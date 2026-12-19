"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0145'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'cf3a45236922694e96e1ade2d07879784ee9c99677ddf64b9aa1188c390229f2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1132b1893d8f9c25a8260dd4653c67e159189f4cf7a8eda87b02f7822b87cc8d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '26ffc8033af97558d7926f12a34bf7ce8a14e8612ee97338138b44ca8571e8e6', '5d2aece9a1f9378aa992f84d4164868ae7374bafdf7ef334b04cab70940679a4'),
    'real': ('P0145-REAL45-R3', 'data_instances/real/P0145-REAL45-R3/instance.json', '3c6ba4787eff1a5ec5ba38291a0f3e0bf2a4d84cc7177ebda5f751871683e013', None),
}
REGISTERED = ('26ffc8033af97558d7926f12a34bf7ce8a14e8612ee97338138b44ca8571e8e6', '5d2aece9a1f9378aa992f84d4164868ae7374bafdf7ef334b04cab70940679a4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

