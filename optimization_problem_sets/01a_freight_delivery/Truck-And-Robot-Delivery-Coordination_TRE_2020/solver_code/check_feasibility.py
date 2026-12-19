"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0177'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ee3753f300aad2ad41e2e23d4e745dd6bda8e274065d32e9994a8702b617c225', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '12701c1fdf90aee93984fd9f38914102eb49bdcedc3f4996530130d4c4b31a0d', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'fde46144a11a7f0d623b59d92258da6b353aacc83ef8f08424614fe283f0b80a', None),
    'real': ('I014', 'data_instances/real/I014/instance.json', '4aa1a3bc5b8d4dd63ac970c4eb7fd344608ed644e0e679a176e40aca2b0f37b2', None),
}
REGISTERED = ('fde46144a11a7f0d623b59d92258da6b353aacc83ef8f08424614fe283f0b80a', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

