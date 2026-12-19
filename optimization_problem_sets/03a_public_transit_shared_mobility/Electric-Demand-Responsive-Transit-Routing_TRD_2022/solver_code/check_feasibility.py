"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0152'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', 'f2df627db0f4f604be7ed47d7f0884408da78a482b2b02b79fcc5debc24dba2f', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '607bd588ad873d555d77ca009e90f8a0937366f30bafce923e0126f7cf46f724', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0ab4608a53893c34d993c98d94f38de1e0fe3e0fdb82a9cdeaa70f501911b84b', 'e2283926a021f66236331215b8c2efd63e5fa61d36ab931324d65751b9491390'),
    'real': ('P0152-REAL45-R3', 'data_instances/real/P0152-REAL45-R3/instance.json', '73dc5ada48914e927620f1ae60f43e4b265f26ec54d2a14669339624e6a4a4db', None),
}
REGISTERED = ('0ab4608a53893c34d993c98d94f38de1e0fe3e0fdb82a9cdeaa70f501911b84b', 'e2283926a021f66236331215b8c2efd63e5fa61d36ab931324d65751b9491390')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

