"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0514'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ea383f63542fda2ffaad678734ca84d9440fa87cf0f7793a5933d9a1db9b0f82', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '63890125b38cbfcf153380990ddce119117ce09fb2f88d8da44d59f542f64d5e', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'f438bce1431e04434f4de5d85da88e2c2b5ccc9af25fb717429b2826fbcf2342', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'f7a2798d4b24bad1caa361072e87365be72f7a6dcdea3a93d278221b9d39608e', None),
}
REGISTERED = ('f438bce1431e04434f4de5d85da88e2c2b5ccc9af25fb717429b2826fbcf2342', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

