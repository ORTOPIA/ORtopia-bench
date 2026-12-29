"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0489'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '66cf1b0171f872d287a68a4828c7b46563fe06fc3cdddc4ac2ccef720faae887', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '28a48e1a4d9f58c639d8a5a14a0a34f154ce1efc196cc3621d73976b728e5619', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'a0db6da90e89388bec5882bb7981625a21e118a33ff4f6cf94dcb012ea343670', None),
    'real': ('household_tank1_resets', 'data_instances/real/household_tank1_resets/instance.json', '9d1074b69fadcd4fe94ba469770e1119d02ec06684ad221664db8f9eb45a5aba', None),
}
REGISTERED = ('a0db6da90e89388bec5882bb7981625a21e118a33ff4f6cf94dcb012ea343670', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

