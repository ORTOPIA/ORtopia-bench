"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0104'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '75c60c62af80cb64a998538e8dd7560aff9e4bb4698a762607b89295a7750e35', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'a315913a8450f3ef46466e4401c07b815948a60819d573e3ec6ed48ee07a950e', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '74729e92eac0b45cda85cba62ed073381a18a5301a09e0364a334c6cda74cdfd', '4a55a2bac294d944da0c652e307c9dec384b7d8dfebf46491e9813789117af24'),
    'real': ('P0104-RTE6515-UC6063', 'data_instances/real/P0104-RTE6515-UC6063/instance.json', '52e4ea5de6bf8201a218f8974748da0e1920621356d1899b9df5568f3dac9714', None),
}
REGISTERED = ('74729e92eac0b45cda85cba62ed073381a18a5301a09e0364a334c6cda74cdfd', '4a55a2bac294d944da0c652e307c9dec384b7d8dfebf46491e9813789117af24')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

