"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0364'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'e3ebb15aef08cd8da05c3de14cfd1a797999f3f657e609584ae4bc9a61586015', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'c325c86c6b9e10441c015606031efee9357409d6796ac96fb65f5ec370dc090f', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'e021adefde5c3109c253ab91bb5f62b7b47e057adafe5d5e1ea0cae1e5518a9d', None),
    'real': ('P0364-TORONTO-20200125-0800-CORKTOWN', 'data_instances/real/P0364-TORONTO-20200125-0800-CORKTOWN/instance.json', 'f4c039f76c0fed417f178dce4946e3b52fc39a4d2328d173ba8719d8e239430d', None),
}
REGISTERED = ('e021adefde5c3109c253ab91bb5f62b7b47e057adafe5d5e1ea0cae1e5518a9d', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

