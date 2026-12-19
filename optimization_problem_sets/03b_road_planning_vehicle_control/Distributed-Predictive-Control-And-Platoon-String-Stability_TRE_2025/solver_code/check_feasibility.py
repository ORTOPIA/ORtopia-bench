"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0482'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6c73f54468414cadc3e157884b8fae0e7d8098d6a79dbfb6d022b31974dc380d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '936e776705f0560e11f6d21341f8d7ca21b4ffe36faf3c0ba22536deff408318', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '3f3100318d4e5ee851f3fc0725c86d7c8c2599f2dcdfae279f9d55fbe62e78dc', 'c60ea66bdef380f6dbe76ce2ffa596a870465223ff7c562ff16b553d0864e520'),
    'real': ('P0482-REAL45-R3', 'data_instances/real/P0482-REAL45-R3/instance.json', 'dfc304baca00fe4ad7d0aa26c2788c40d2f5a3509623fae087470955d20de917', None),
}
REGISTERED = ('3f3100318d4e5ee851f3fc0725c86d7c8c2599f2dcdfae279f9d55fbe62e78dc', 'c60ea66bdef380f6dbe76ce2ffa596a870465223ff7c562ff16b553d0864e520')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

