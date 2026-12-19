"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0513'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'd4eee812ecb8a75da8b5981438db69da7ee527191a598d9587fb6f73625bdb36', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'cb79920479b2dc99f9e05643814e2c221a60ecbf3e03e657c3c75d2d3da0a165', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '13dfae3103e29851ba8512d117b15ae2cfe6ed558acc5ee85b8d75968d2694c5', '56c7a7f239032fdd809f3ba46db4b9cb321995ae0da584c8eeb87b7f6bdb8ecd'),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '8a1ba61b09b151cbe69e11d5bb7d0377fb9fca4bbc104311a4ab778815f29736', None),
}
REGISTERED = ('13dfae3103e29851ba8512d117b15ae2cfe6ed558acc5ee85b8d75968d2694c5', '56c7a7f239032fdd809f3ba46db4b9cb321995ae0da584c8eeb87b7f6bdb8ecd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

