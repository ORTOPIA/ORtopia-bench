"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0467'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6ef027938f684fb807b9b6bb672fe449ecd8affb467411888eaa41e0e11fea79', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'ec10c16fd761b2535409156e43185f2bb4a9331ceac84116bd6a7fc3327a09ef', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5a8634abb9769f052cc80afb527a9f3dd45fd4477a055e7ec6bc4e219124859c', '7760c9daf13086a347931d675a344a1f5387775a2d4e6cb04831b49225c8d844'),
    'real': ('bank_priority_diffusion', 'data_instances/real/bank_priority_diffusion/instance.json', '95e446b4cbed7c6cb94ae6272ac5c344cd6eb97d24e63118fef881f92bc629ef', None),
}
REGISTERED = ('5a8634abb9769f052cc80afb527a9f3dd45fd4477a055e7ec6bc4e219124859c', '7760c9daf13086a347931d675a344a1f5387775a2d4e6cb04831b49225c8d844')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

