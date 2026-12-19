"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0427'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'caa41f56074ed9950fb770ee4b1d7d06f817399b3513fd5e902b213a67ac77e3', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'ab9f8c27f6ea7434ad981380035ab2fe9cf851076badefe51f094761c1ba136b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c788e140d8dd727032ecd898d6cef21d7cdeff0e4ee5b9c791843ce84d117793', 'ea93ae3e9349325dd50762d0943a43731fb4f5bbe04f53ba666c25b649782858'),
    'real': ('I012', 'data_instances/real/I012/instance.json', 'a7c734df1b9328c83b079779ef0e78b4297c9224e54959159d63e4398895131a', None),
}
REGISTERED = ('c788e140d8dd727032ecd898d6cef21d7cdeff0e4ee5b9c791843ce84d117793', 'ea93ae3e9349325dd50762d0943a43731fb4f5bbe04f53ba666c25b649782858')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

