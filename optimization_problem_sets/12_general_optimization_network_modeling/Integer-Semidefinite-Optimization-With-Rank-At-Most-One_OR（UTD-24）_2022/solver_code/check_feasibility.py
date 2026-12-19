"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0543'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '38d8edef95a1497ecd12b019ff554328657182be87b6208b70c3de7474eb31eb', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'dfaad7c27c7e6ea4fdbd2e3ba0f8aa10ca7f7d6c20555ef8bf143145b81aff69', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ab0fb13b4887e69437f8ceb5502c6086d0a79dc4ad305b7f761d6c6c51eec3ba', '609d5ed893bd0625bec9c7d77559fc7d789ec4355e4c0d621bc393e41501bf75'),
    'real': ('P0543-REAL45-R3', 'data_instances/real/P0543-REAL45-R3/instance.json', 'b2bf3dd7a0cdaf69bda1a361d17df2feb125ebf8c2d3cfef398b76b61a338190', None),
}
REGISTERED = ('ab0fb13b4887e69437f8ceb5502c6086d0a79dc4ad305b7f761d6c6c51eec3ba', '609d5ed893bd0625bec9c7d77559fc7d789ec4355e4c0d621bc393e41501bf75')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

