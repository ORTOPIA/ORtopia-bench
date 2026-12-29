"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0517'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '7521537ec316c1d366d5fbc762a53ec7410566607c17d93980c6e0ae119cba66', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'd80dfbf00287a3928b9ce07372981f2a51de3f3264ca96368c2729c3396c8a39', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'cb73fb2a3e989d31032959535a9ea7baa62e478cb135d794450044194c820920', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '49aa091a967b9c853967739960b835fa2eaa7e79e027ae83962fe5d32c44067c', None),
}
REGISTERED = ('9e772952f7e4bcdc04d26636712eed9a38c6a335471699c8d5ec7328dbac1c64', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

