"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0056'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '61e9cf2b37fa6e1edfe7080192bc68573354424e5e320b6b79bdc7a53e18a8d2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '278c9bd0c66fd2caa194b16325758708e6ea99504b5a15aa440f9eb6134a6729', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '3a1caccb92ddcd1a5ff1b8b3eab656e491ededb5bfd93821e618297b6165d295', None),
    'real': ('I011', 'data_instances/real/I011/instance.json', '6f3b3e1937fefacd14e391056cb33c6d446560f73ada2f3430f5fa9cd471f8c0', None),
}
REGISTERED = ('3a1caccb92ddcd1a5ff1b8b3eab656e491ededb5bfd93821e618297b6165d295', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

