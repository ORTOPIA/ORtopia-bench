"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0122'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'cd6b6a0a01c4e57598260bf19e69612486cdd785f6127194cb181a65600e637e', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'db02ceacc2baf33cc17dbbba1bd72b897b639fd401b1c34c2b56391a45044108', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'aa841b529d20b3f8895f1fbaf659032419dbb3b6a8546454f227897cd1dd916d', None),
    'real': ('I013', 'data_instances/real/I013/instance.json', 'fca0619e5b38961c0717baad1510555f925b8cb1033e550eceb8ed231e2f5c94', None),
}
REGISTERED = ('aa841b529d20b3f8895f1fbaf659032419dbb3b6a8546454f227897cd1dd916d', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

