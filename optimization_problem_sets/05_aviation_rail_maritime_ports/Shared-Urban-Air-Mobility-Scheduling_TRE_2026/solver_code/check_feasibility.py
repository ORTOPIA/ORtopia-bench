"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0161'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a5e7225659a5a15705582548f881b2cc0c3b8a42a5fa8d3b71b168542fe04f0e', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '171bf16f9555329512e1ed068fd0bce95443c0dc727d5c437de62ae51043824a', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'cdef06074a19dbba6f04621fa55ed7e551678e135cd0462c82cb6d055f687ef8', '48199d0605f48f9f113b0016771271ed7d3efe52f60d0986ff89ba038051ab98'),
    'real': ('P0161-REAL45-R3', 'data_instances/real/P0161-REAL45-R3/instance.json', 'd19d841852ffae93b2062b498b5963d7839c541c813c6315a38c9fb1360798de', None),
}
REGISTERED = ('cdef06074a19dbba6f04621fa55ed7e551678e135cd0462c82cb6d055f687ef8', '48199d0605f48f9f113b0016771271ed7d3efe52f60d0986ff89ba038051ab98')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

