"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0046'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c33e01d7a243eb824085cb6d7823fc30eb9adbfcb69c4aa994694cfb85748ce6', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8ed178172a512626145c9ef4562c7b0f9279617e00266a30eab41e0ba47eb46d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '830768af8a66d124bf6e5370d5c6545eb2af81f18d95cf23a89cc31e3c973471', 'b2b36be6518212eaaed9d4504e6e2cfffe4c4e46acbd0ca7e6ae9830a0283828'),
    'real': ('I012', 'data_instances/real/I012/instance.json', '46c8a5ca456475120793e47027c93fabe477da2e547050fcc30c5858b1863716', None),
}
REGISTERED = ('830768af8a66d124bf6e5370d5c6545eb2af81f18d95cf23a89cc31e3c973471', 'b2b36be6518212eaaed9d4504e6e2cfffe4c4e46acbd0ca7e6ae9830a0283828')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

