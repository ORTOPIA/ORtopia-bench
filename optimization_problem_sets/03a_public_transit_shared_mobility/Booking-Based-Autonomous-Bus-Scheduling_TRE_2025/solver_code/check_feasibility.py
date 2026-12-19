"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0110'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'b2357b82a461d3ea5bc986cc18e60f4a5ecd73f238a9547c38622bec4360de83', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '13d612be6f880836f777333cb25711ffb7f66f46e2a4f632c2ea2d4defd37d4d', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '0b8ceea95b0a6790c0b9ecba5c9c4d318cf07b3f75a24e2c9506a6d779df175e', None),
    'real': ('P0110-REAL45-R3', 'data_instances/real/P0110-REAL45-R3/instance.json', '0fa9c4613f6da42ef0e4a298ff27d9331b974fea50abc8173436c26492e74631', None),
}
REGISTERED = ('0b8ceea95b0a6790c0b9ecba5c9c4d318cf07b3f75a24e2c9506a6d779df175e', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

