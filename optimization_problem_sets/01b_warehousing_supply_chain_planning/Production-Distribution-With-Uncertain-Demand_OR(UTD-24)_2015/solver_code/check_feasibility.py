"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0030'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '737be2b1121d199d24d8d34ffefae97a9c66c4d7bd3db2f11cc8856490068b33', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '05c326cfcb362944fdbcd38d27bf75cb5bc832ac1c0251e66eeb1ce90a13f491', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b3fd59010115b377427c99f903a0dd7744db8cedeccad4512b2f29bd6e9a0711', '12ab3470186ab6bdc58fd8961c5fd3c8dfe7b31e4557fd06708e38d87f3e8706'),
    'real': ('P0030-Iowa-Production-Dispatch', 'data_instances/real/P0030-Iowa-Production-Dispatch/instance.json', '6e71da69f84278c53d9600b01c47b159c611d0243323bff140786f7907773309', None),
}
REGISTERED = ('b3fd59010115b377427c99f903a0dd7744db8cedeccad4512b2f29bd6e9a0711', '12ab3470186ab6bdc58fd8961c5fd3c8dfe7b31e4557fd06708e38d87f3e8706')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

