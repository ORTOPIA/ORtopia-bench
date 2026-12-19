"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0537'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a9a1633c24aaf058fb5d31f16de1251897a1211627b104cc86e78098957048c7', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '62eea3067dc70e77d590c344dc608427d9d5f8f30c3dd14cc853430b423d2ddc', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b0593064c89f1c6574d5af12e475718f7e021b9458f0b3e1092b96d17da46b05', '37c9b9cbacb896b402268896c5ea5a49159378fa6d54fd25702c4eb1feaa86a2'),
    'real': ('P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2', 'data_instances/real/P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2/instance.json', '099db268e85918288713f6cb1fbe221788472ffa571f71487afe5c906f452fd0', None),
}
REGISTERED = ('b0593064c89f1c6574d5af12e475718f7e021b9458f0b3e1092b96d17da46b05', '37c9b9cbacb896b402268896c5ea5a49159378fa6d54fd25702c4eb1feaa86a2')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

