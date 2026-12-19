"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0274'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5c9aa1df08344bc85174c897660c5a14a13208bf4b3d4bb6febb13e5613f6f46', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '997b1e46624ce8d570791b66a46574dfc39eab0136ad5bccca34473fb9596381', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '38ddbb16672c01e287f3ee3006012d9d295133fe221922af4675de164d9f5f46', '71e1c5d0ef27f00bc9ac4c0824938cc915ac71ef920271d332153cb24843f3eb'),
    'real': ('P0274-QBUZZ-GN12-1500-1800', 'data_instances/real/P0274-QBUZZ-GN12-1500-1800/instance.json', '759598da2aeb923a882e5460b3db73537146ce8905a4454d4212500d5238aaa9', None),
}
REGISTERED = ('38ddbb16672c01e287f3ee3006012d9d295133fe221922af4675de164d9f5f46', '71e1c5d0ef27f00bc9ac4c0824938cc915ac71ef920271d332153cb24843f3eb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

