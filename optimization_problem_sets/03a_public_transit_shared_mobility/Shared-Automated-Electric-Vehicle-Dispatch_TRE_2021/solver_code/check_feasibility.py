"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0451'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'dca526425dfca39dafe5e49896beb601befa8d7415bc2ab96113833fe9ac799c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e43d836ce037d788a8ac6b1265e573653e0251e4488afde3213f20582da38050', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '51bc26978f9c3fd773ba307ac218d8a57b2a9641ad122ededc0b17b0aea08a19', '14d9e56ca245007da5600758ae8062e231111bc7aaa3ccebd29ca73a7a537062'),
    'real': ('RideAustin-2017-03-25-ten-minute-epoch', 'data_instances/real/RideAustin-2017-03-25-ten-minute-epoch/instance.json', 'c9f63825434d80a33f1b5498398c05b923a0974f7423ce80668a46afe77acafc', None),
}
REGISTERED = ('51bc26978f9c3fd773ba307ac218d8a57b2a9641ad122ededc0b17b0aea08a19', '14d9e56ca245007da5600758ae8062e231111bc7aaa3ccebd29ca73a7a537062')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

