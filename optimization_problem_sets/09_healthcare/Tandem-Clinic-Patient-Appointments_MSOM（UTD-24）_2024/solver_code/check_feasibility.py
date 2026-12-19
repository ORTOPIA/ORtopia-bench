"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0001'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4c8362ebbf24c3bed44d5815b8a883ee2571eb657f2498543d90e05523dcca0f', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '130a7064416c2cbd509554bc0335d17ae72a6840cab6fc872bd55ca934d5e807', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b3f394b193f8c333f999cc64a7edc1bbeeaba12c47f241c21814db8ca7941bf1', '38700b5488b4a23db1680831da1383a60b8bc432f0a3d1901ada1db62de6bfbb'),
    'real': ('P0001-RFID-three-station-consecutive-clinic-days', 'data_instances/real/P0001-RFID-three-station-consecutive-clinic-days/instance.json', 'e3321648aaf98847fca0df3e90160a930e78a23a23ef95c0bb683a482add0b9d', None),
}
REGISTERED = ('b3f394b193f8c333f999cc64a7edc1bbeeaba12c47f241c21814db8ca7941bf1', '38700b5488b4a23db1680831da1383a60b8bc432f0a3d1901ada1db62de6bfbb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

