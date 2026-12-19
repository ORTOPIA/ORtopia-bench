"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0536'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9976d73907e5a766e6713636e34c0676ba515eb1bc7d364d5fe50f6e44ad1473', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '18927f8a82a8da1f16593a0e3ea07ba034f8741444bed3a353e8f451a9f30afb', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0c9b4121ab650b30dcc823b690f1cd4246f1a38e7dfe0596ecc63871ab49b6e7', '036ddc4694d448dfc0ad3a65257d16a9c80026928c7c35fb06c68ff5205c9ba8'),
    'real': ('P0536-HANGU-UNIQUE-HALFDAY-13', 'data_instances/real/P0536-HANGU-UNIQUE-HALFDAY-13/instance.json', '7cef757274d19d5e811498e6515c5ffc0e9310e6f5d39a6b42840ce7dcdadd5b', None),
}
REGISTERED = ('0c9b4121ab650b30dcc823b690f1cd4246f1a38e7dfe0596ecc63871ab49b6e7', '036ddc4694d448dfc0ad3a65257d16a9c80026928c7c35fb06c68ff5205c9ba8')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

