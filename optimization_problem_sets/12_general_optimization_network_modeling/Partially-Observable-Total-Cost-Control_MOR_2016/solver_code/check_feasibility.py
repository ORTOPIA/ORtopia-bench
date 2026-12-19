"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0540'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6e8026501864e8d4bdd7e8e5cbcadcdd3ae3471b7a548673cdcf38477e65f8ec', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '6586a5c7c54ea62cabe8576941cce4f6fa6f4deb3977cdaa7bbe342b816c1fab', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '978ee558f72d7e79b8892f6d68931071cceb52c10c0f059d9dbfae954dcfd192', '7fa6f6e0f7c6ee51100be4c5a8f1b44f56f07f01bcb4c0736efbe9caf60b5224'),
    'real': ('P0540-REAL45-R3', 'data_instances/real/P0540-REAL45-R3/instance.json', 'e9bb280182e2a9aa13fec103e00a4876e891dc60c98820938f3461ddf4e6a522', None),
}
REGISTERED = ('978ee558f72d7e79b8892f6d68931071cceb52c10c0f059d9dbfae954dcfd192', '7fa6f6e0f7c6ee51100be4c5a8f1b44f56f07f01bcb4c0736efbe9caf60b5224')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

