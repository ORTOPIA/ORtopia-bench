"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0459'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'df0b36974535ab87dbf42d2b93341174c9db1d48e6b3fc897ca56df1dcd6be85', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '2998b20a53edb841c99bda39b48695238f349958fc828ee62322dab7a0cdc866', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ec4577e533dfb77f3441983d6ab3c61e9c0af16a1525a1dcd4bf22e58ba05620', '90ae7b0dd9de8d866776d8e1f1384277f661d9edf049d71c3c1b5902c7334e91'),
    'real': ('manhattan_pothole_dispatch', 'data_instances/real/manhattan_pothole_dispatch/instance.json', 'e9cd9ad47d14594cf4bde785bee1ffeca9d3ec9041087fe969fc23f639094938', None),
}
REGISTERED = ('ec4577e533dfb77f3441983d6ab3c61e9c0af16a1525a1dcd4bf22e58ba05620', '90ae7b0dd9de8d866776d8e1f1384277f661d9edf049d71c3c1b5902c7334e91')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

