"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0483'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '93e3214d8a40767eb19fbb8b5ee558cb4f06ad9d91119ca4c4fcfc0a896cf8b4', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'f98d2af1bbd0745bb8f846373970a934c2c989f325ed1bd732481c0bee7633f6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0bcb810e15f08ab714ca97980886a4f4df27658a2fdb16c602fdd5628b53ebac', '2a82fe53ef2d11498caea7365d2be992805746f347ab5fe1ab0c6a45061a6fb4'),
    'real': ('nyc_queens_brooklyn_202002', 'data_instances/real/nyc_queens_brooklyn_202002/instance.json', '510b43b28b702803645d52d83a0af32052b23fefdbcfb8c78779c7d315f02f01', None),
}
REGISTERED = ('0bcb810e15f08ab714ca97980886a4f4df27658a2fdb16c602fdd5628b53ebac', '2a82fe53ef2d11498caea7365d2be992805746f347ab5fe1ab0c6a45061a6fb4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

