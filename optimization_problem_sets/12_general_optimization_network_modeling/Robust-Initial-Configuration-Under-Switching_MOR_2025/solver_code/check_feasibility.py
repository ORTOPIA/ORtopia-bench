"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0542'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '36669252c6d4dc23f20b14330468c3abcff4716bc5c86511da5d48da94130679', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '06bbaac3a4929f71d1f3529a37e62ccb312f6b7f946e13bf200ecebff59c7c23', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '916928f4ce4f378545504455dc87a1e3615e75a15c651b37a45e4a394492e18f', '9cf913e20c90fd5df8e7d5cc6e6c45fbf9c78159209aa4fe6bbe39ca7d4234d9'),
    'real': ('IV-09', 'data_instances/real/IV-09/instance.json', 'c656e806118e27a1068a670c465b129fa6390c7772b37fdc6c382fad296cd493', None),
}
REGISTERED = ('916928f4ce4f378545504455dc87a1e3615e75a15c651b37a45e4a394492e18f', '9cf913e20c90fd5df8e7d5cc6e6c45fbf9c78159209aa4fe6bbe39ca7d4234d9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

