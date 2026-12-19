"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0438'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9d0acb82defdf6a54108adcc40a07da1a3743aae019c083dc3461a21ec4eb56b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '29398b9be6feb153a4ed76d29c3cc010eac9c8bd395d24fbfa745446f4e37d7b', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'a15407e4c939d53684554978ac7dcc37b01c4f8a766567cd911a02de46586643', None),
    'real': ('polish_winter_line_scopf', 'data_instances/real/polish_winter_line_scopf/instance.json', '0144184b083c608a2d6f16f2d4ac723b200e8f8c5a43fb81d5964ba5a29ec19e', None),
}
REGISTERED = ('a15407e4c939d53684554978ac7dcc37b01c4f8a766567cd911a02de46586643', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

