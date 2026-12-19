"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0074'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6d3077d4f6afa2f3e4112e2743eb037042903ed6d1d6943a8a652653686cb60b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'a8633c024f56224cfbd221cab29ec09bbb6bcf95c575d843b1db12093f929d3b', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'e18753488c31cae89c10bc549ca7abd9c149da90f6ccea226dbd08c655f0f7f6', None),
    'real': ('I012', 'data_instances/real/I012/instance.json', 'd0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082', None),
}
REGISTERED = ('e18753488c31cae89c10bc549ca7abd9c149da90f6ccea226dbd08c655f0f7f6', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

