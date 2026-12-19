"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0503'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'c41624ad26f468a65e4c05242098f0da602817dc82b550fc63076e165abae259', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5a8a96293937d8277e2b59d036554dc6ae87735dd8ea5e22b0e6323baa9df470', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5eb76c7290b70e5aca2043cc0a5ea0e938d9c68e40efc1c7451dcf4e640fd526', '2eb04400bb4a0aa57a02178e415d4b30ccb1346709d8561ef7f59112e3836eea'),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '9482297de042c10d78ef56167847033cbb699426826584e164e23ce73b7158ce', None),
}
REGISTERED = ('5eb76c7290b70e5aca2043cc0a5ea0e938d9c68e40efc1c7451dcf4e640fd526', '2eb04400bb4a0aa57a02178e415d4b30ccb1346709d8561ef7f59112e3836eea')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

