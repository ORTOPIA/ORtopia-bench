"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0110'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f0648057cd7d301ce2b08100cdfbbbe04bceba982309eeec222c9974f7baf625', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '3a19ea168ce504034197455d8f21c4b9d047696b359a9be33721a4d471536ff2', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '745e87d386f1b49fa587b29868bbbe27b344bf9039ebd57ef516f277464f639b', None),
    'real': ('P0110-REAL45-R3', 'data_instances/real/P0110-REAL45-R3/instance.json', '050b175279f4f5aa77f20ca294b2a587d57e64c7aef17bb31f187ae47eafe932', None),
}
REGISTERED = ('745e87d386f1b49fa587b29868bbbe27b344bf9039ebd57ef516f277464f639b', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

