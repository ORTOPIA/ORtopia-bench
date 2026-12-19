"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0441'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '55e6944bbcdb327115d719297fa71fbac46708aeaba54f0c4890c0e18ca3cd31', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5bcc52ecd75322667670d3ea086fc0d2c0cf537ab682f1e0f8258c39ae829504', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'bde225cfc44e175652506ec5f30aa439858075997d7891bd3956cfbd3cb91d6f', '9abc68a848c666da8ad926251faefdf5ed6b1ebd8439bc7185f273e07b496014'),
    'real': ('P0441-real-contract-network-v2', 'data_instances/real/P0441-real-contract-network-v2/instance.json', '451894977abf0a7f4d836d5a35b992d78550ef0725d3606b4e8abc7d61f26276', None),
}
REGISTERED = ('bde225cfc44e175652506ec5f30aa439858075997d7891bd3956cfbd3cb91d6f', '9abc68a848c666da8ad926251faefdf5ed6b1ebd8439bc7185f273e07b496014')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

