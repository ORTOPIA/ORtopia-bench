"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0494'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '36d94e44902ce63d5450eb6701bc7ddaa882c224ec1b408669307ef2cab34df6', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'edb0769235dcd8ed340bbd7b3468ec153f2c9b201e55cc2cb075cdff127f97b5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ae45878dcc33760fad48b9319c2531a305830664ba07ec0bd769d95117227e7f', 'e5b8d44c85367545bf24412de3b1357176e0ac200ef797f0c39a4f25786d77dd'),
    'real': ('lockernyc_mobile_pickups', 'data_instances/real/lockernyc_mobile_pickups/instance.json', 'e6ee715b97c6576e5dd7617c2ee7b64ab95563adbeab02798a49efc2219bf9ad', None),
}
REGISTERED = ('ae45878dcc33760fad48b9319c2531a305830664ba07ec0bd769d95117227e7f', 'e5b8d44c85367545bf24412de3b1357176e0ac200ef797f0c39a4f25786d77dd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

