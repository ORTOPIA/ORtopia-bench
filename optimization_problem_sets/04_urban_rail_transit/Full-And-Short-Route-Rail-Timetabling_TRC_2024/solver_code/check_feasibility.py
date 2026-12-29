"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0158'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '46a10bf5601c9f6e0f3b7f58904088dcd1a6a1f31053e24d93bbada9b495fd93', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7655317d5ea45430f3f78837753c931adc74f159ff8b0ba2d70fd56820099b23', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '24207467f4bd8c18d9e58c035afdee4aa6ea2fc566564b4db324f37e64db9369', None),
    'real': ('I012', 'data_instances/real/I012/instance.json', '8475a8b60194dd291db2804fce8731038a24b902cb76cc7d2fe08a66dd2bd7fa', None),
}
REGISTERED = ('24207467f4bd8c18d9e58c035afdee4aa6ea2fc566564b4db324f37e64db9369', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

