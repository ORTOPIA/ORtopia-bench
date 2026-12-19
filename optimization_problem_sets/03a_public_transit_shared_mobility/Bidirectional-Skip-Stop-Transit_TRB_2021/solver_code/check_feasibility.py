"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0529'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f73e97d954683db1e8add34dadba1cb52fc01a92a420aeb57fc07a4e334f3ecc', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '2771a4d046e3d2f29af399365257ac9c595013d8ced83eb9303ceda80b60b4f2', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'e9e76d4bd16189686ab11c1cf81911398fb75f567831ecf9c2a366e1d918ebd6', None),
    'real': ('III-05', 'data_instances/real/III-05/instance.json', '2e43a2933ea9b078e326ea17aac2cbec9b809db68506568b898f583792c22151', None),
}
REGISTERED = ('e9e76d4bd16189686ab11c1cf81911398fb75f567831ecf9c2a366e1d918ebd6', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

