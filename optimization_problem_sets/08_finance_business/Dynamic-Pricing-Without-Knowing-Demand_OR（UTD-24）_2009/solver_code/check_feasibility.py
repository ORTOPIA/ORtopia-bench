"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0522'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '21279343e7b328b63d87991a0ebb22bc0573e52a323a7dd5f48da3d8318a7ff7', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'fd2948c661e786f7c442e5f6f1729ca0649bb0a284022c7884e2e901fc3cd3e2', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'b245774dab24a4e4920823ed9784796af029d1b03b273a995c0f34d86eb257ca', None),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', '0c92aed241277520b29d653e42f0343f9c9bf0e661c6d489ca1e6d884205b122', None),
}
REGISTERED = ('b245774dab24a4e4920823ed9784796af029d1b03b273a995c0f34d86eb257ca', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

