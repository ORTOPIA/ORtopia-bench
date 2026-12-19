"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0018'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '643b8c881821d00377dd0aaf05821f4a1fcf4440b0de1c0ce5c50ae3ea10b109', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '750101ea59c8e85b8809eff1b45bd5018f71337d4ee847691b222d05ae429e19', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd19ce2c8c069f6d209637f4bdb083204b16091b33f70d65a8109202e66119218', '40003c3b78be53250603b44c9510cb85667670ca582c4c93ee1ed10d6e11b786'),
    'real': ('P0018-REAL45-R3', 'data_instances/real/P0018-REAL45-R3/instance.json', 'e287fe57fe4ba46bd7aff30552730115fb3c91cba2994c257fde0e0c905c7316', None),
}
REGISTERED = ('d19ce2c8c069f6d209637f4bdb083204b16091b33f70d65a8109202e66119218', '40003c3b78be53250603b44c9510cb85667670ca582c4c93ee1ed10d6e11b786')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

