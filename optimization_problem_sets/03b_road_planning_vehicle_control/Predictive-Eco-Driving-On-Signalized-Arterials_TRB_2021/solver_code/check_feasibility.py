"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0477'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'c5ba3c3ead8ce953148d6fdb492f4a41d4dc45b2dabda6d34f0dbb490e2c9f90', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'e4a613d84aeb29a51391398c007ffdca1d90f2a56dc98e420c99cb5c6b3da9ab', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '9ca2ad3abbb05e5e48804fbbe54f67c04b2f02b579519d1b83d0f7a45a36cef0', '34f72af2b9f5842ba7ad7cdb5ef40704ecc0a3cf9dce3c219259a2e3c9fefc20'),
    'real': ('P0477-Tianjin-Signal-Exact-SDP', 'data_instances/real/P0477-Tianjin-Signal-Exact-SDP/instance.json', '960bc14d5e309d45e96156d1fd7f00d32e0a9b2c7f047dd96308263f7b64a735', None),
}
REGISTERED = ('9ca2ad3abbb05e5e48804fbbe54f67c04b2f02b579519d1b83d0f7a45a36cef0', '34f72af2b9f5842ba7ad7cdb5ef40704ecc0a3cf9dce3c219259a2e3c9fefc20')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

