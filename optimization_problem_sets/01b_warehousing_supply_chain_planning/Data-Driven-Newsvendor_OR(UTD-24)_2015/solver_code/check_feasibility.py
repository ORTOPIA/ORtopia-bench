"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0535'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'e25d8365bd791839804a9b2fc89fe7a1f2c33db695c05c64d809a4950aaed1de', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '2d340a315426494f4be071011150b84377cdcf493b46e59acdaddf0f56cbf2ea', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '59d815f8fb25c09bca9e31f93a9f798da6ba58cb8b1df0d2fbff28ee78782566', None),
    'real': ('P0535-FRN783-COUPLED-STORE-CALENDAR-v2', 'data_instances/real/P0535-FRN783-COUPLED-STORE-CALENDAR-v2/instance.json', '55f6360a30a5fd1e92ccc7d2bf4bd19f99979f8b9d0c02cc59850b433cadd81e', None),
}
REGISTERED = ('59d815f8fb25c09bca9e31f93a9f798da6ba58cb8b1df0d2fbff28ee78782566', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

