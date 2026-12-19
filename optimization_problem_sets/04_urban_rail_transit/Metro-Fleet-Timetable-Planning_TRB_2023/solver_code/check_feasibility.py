"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0409'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a19d3ad1b57d963a5652baab0a4ce1599a30e19a7a792a6a88a6af7dafbbd2b0', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '98cd60398d09b1c58591f1da7f1d8542f19c046dc58f8f32dae22f9861e8d4da', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd0de2c946e40db669a63a52604ef53d905780f1e99b16a5074d365e198ce5dbf', '9dac2272a4749cce94a0fea2375e8d2bd9d14a427002f62166151befe6a434dd'),
    'real': ('P0409-Zurich-VBZ-4-13-Sunday-2017', 'data_instances/real/P0409-Zurich-VBZ-4-13-Sunday-2017/instance.json', '9b341c5fc6bae6264f27600c41f6f8a84efbcad89fdb284b66252878adc5d545', None),
}
REGISTERED = ('d0de2c946e40db669a63a52604ef53d905780f1e99b16a5074d365e198ce5dbf', '9dac2272a4749cce94a0fea2375e8d2bd9d14a427002f62166151befe6a434dd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

