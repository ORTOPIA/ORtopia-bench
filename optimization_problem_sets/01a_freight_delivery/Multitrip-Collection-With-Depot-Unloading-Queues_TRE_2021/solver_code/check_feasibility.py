"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0094'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'bf8bb82cb0165673734ee2114605070de7065924b60d1318932619e155fed3d4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '41047b042985121451c094996d94eda0410b364c92ebcd297f35e5ca567537be', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5de6ba5c0f5de615a9011b0005f4660d6acc8cc6e8afdcf497e75a5edd71e800', '5dde72febf413c1cfe32a738cb1a33eaf279b126d86867c83adc2e5474d0d819'),
    'real': ('P0094-REAL45-R3', 'data_instances/real/P0094-REAL45-R3/instance.json', 'cdbc345ddfb523c50b552fba7d78e60ec51bb1386791aa815ec4262f64071c5e', None),
}
REGISTERED = ('5de6ba5c0f5de615a9011b0005f4660d6acc8cc6e8afdcf497e75a5edd71e800', '5dde72febf413c1cfe32a738cb1a33eaf279b126d86867c83adc2e5474d0d819')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

