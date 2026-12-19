"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0518'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '6863ef09e92165b7c54be2f96c85e9fd4d7983004cc47d8c910e512be1f94f6f', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'e334d476ed3f0593ae384050eea3b67ed45227208befd4e1298f84ee5ca88a6a', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '76aee8ef718a0640207657f67dd05b993580e8c2ebe09500fa1611ad9bafaede', None),
    'real': ('P0518-REAL45-R3', 'data_instances/real/P0518-REAL45-R3/instance.json', 'cec1a7d4e79a80c7a33c2172e42653e89ea3fc9b23e4e918e571c3e637736a7b', None),
}
REGISTERED = ('76aee8ef718a0640207657f67dd05b993580e8c2ebe09500fa1611ad9bafaede', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

