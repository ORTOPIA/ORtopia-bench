"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0270'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd200d0666386ad36175f59d77d07ac78f28643f535a216dfe47aea8b3bfa2afa', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'c3c81f721cb302a2fe4952baab5630bafe379fec1513bb7fe64cc0b35032c5f8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6e934cd333c7686a2d9fd96570a8af97cca9b4840ce21c95bb6070194adfcb78', 'a3a17c8f63632693b728deb9b29a2f40b94ad40523fcbf53a37e04c435058bb1'),
    'real': ('P0270-SP-Westbound-shuttle', 'data_instances/real/P0270-SP-Westbound-shuttle/instance.json', '7ee0ed52a252add0ed7e6a762bf42db8c2e1ad2b234e389f7a8c6d76180f4939', None),
}
REGISTERED = ('6e934cd333c7686a2d9fd96570a8af97cca9b4840ce21c95bb6070194adfcb78', 'a3a17c8f63632693b728deb9b29a2f40b94ad40523fcbf53a37e04c435058bb1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

