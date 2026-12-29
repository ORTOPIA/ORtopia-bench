"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0527'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '62a55abd5daf1f402b1c093dbed21ce8aeba6cec1a700f75780a258acf199b7d', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'd54a6b15c0c9432f60f905f1def0814f54d7291871c3040e1a44b5d623fb675e', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ee2f9a9211fecd72cc865bc5382d33c678755af56da8b460e69c8e49b2aad17b', '6712db18e5d96883866f6c7d51d64c9368dbd4b31fcfe5fa628f361420bb4b6d'),
    'real': ('III-03', 'data_instances/real/III-03/instance.json', 'a5a33dfd22488a0a731ed1cfab06e9c4606c17e97d92ba9fd28360294fed5ed0', None),
}
REGISTERED = ('ee2f9a9211fecd72cc865bc5382d33c678755af56da8b460e69c8e49b2aad17b', '6712db18e5d96883866f6c7d51d64c9368dbd4b31fcfe5fa628f361420bb4b6d')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

