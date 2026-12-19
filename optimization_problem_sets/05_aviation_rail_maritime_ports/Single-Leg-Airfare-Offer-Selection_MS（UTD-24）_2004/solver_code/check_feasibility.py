"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0447'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9c81448ba63d4da5aa6f5b943a107c827d6efa26d33c5a95e926a6bec1b51c83', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'b188e4717376b243f956ccb85361acb2a57206ea43c1d170187f2c37c98d6620', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'e400910b60d05346116a5e669743606d0bd0c099237bb907707dc6a3b169c72b', None),
    'real': ('P0447-REAL45-R3', 'data_instances/real/P0447-REAL45-R3/instance.json', '514db11d0f39b6912d134e0070f433f9cff34b727ff1fdb34bb3d9423ff4b661', None),
}
REGISTERED = ('e400910b60d05346116a5e669743606d0bd0c099237bb907707dc6a3b169c72b', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

