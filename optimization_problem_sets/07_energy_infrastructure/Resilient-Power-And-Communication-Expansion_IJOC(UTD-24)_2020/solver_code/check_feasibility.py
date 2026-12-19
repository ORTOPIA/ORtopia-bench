"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0165'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', 'bf1d1d74be56ff65e27424b79a9898f16ec3ea92037a9a6db33a29e58c052b7a', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'edf48d7fe02a93f7f865449272d4f6a0bacbc9f55fd70257b73eb49eb04ff6a0', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '2a98217d8d6169de0584d6d06c5e8c6bfc2cf422c362c17a5765a767be5bca97', '28e97210482a0a569fffac8013d18c03e6e2617ac081e0561936bf9b673a85b7'),
    'real': ('P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1', 'data_instances/real/P0165-EPRI-CKT5-ANONYMOUS-LATERAL-N1/instance.json', 'eabc726b7af3b1cb57511f2d04006234408487ca28b130de2b59ff142ceecfc4', None),
}
REGISTERED = ('2a98217d8d6169de0584d6d06c5e8c6bfc2cf422c362c17a5765a767be5bca97', '28e97210482a0a569fffac8013d18c03e6e2617ac081e0561936bf9b673a85b7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

