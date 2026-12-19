"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0494'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '36d94e44902ce63d5450eb6701bc7ddaa882c224ec1b408669307ef2cab34df6', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'edb0769235dcd8ed340bbd7b3468ec153f2c9b201e55cc2cb075cdff127f97b5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b991c271f801184a6d1a055384d837d303788eae7e956473f745fbc70986668f', '42ae4a9e059f859bc286f70ff1959d2d76d5c016f9e27903b714f1145e91592c'),
    'real': ('lockernyc_mobile_pickups', 'data_instances/real/lockernyc_mobile_pickups/instance.json', 'e6ee715b97c6576e5dd7617c2ee7b64ab95563adbeab02798a49efc2219bf9ad', None),
}
REGISTERED = ('b991c271f801184a6d1a055384d837d303788eae7e956473f745fbc70986668f', '42ae4a9e059f859bc286f70ff1959d2d76d5c016f9e27903b714f1145e91592c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

