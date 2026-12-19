"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0024'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '03a78b65e1dda9521dce19e08fec252995fa3ab5d0d3e8d07b2fc8a7ef6da6fa', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '9782fa59b1fcff9d471bf4cb9f9b2ead4bb48f08a0db8696a8fd96c35c871853', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '33b51341929f266e4921b13e890954920c9ffccd5613c7f6c5e447d6e578e2f9', '088c5fb8c01821c839a7ccc5e56bd38118e60a8e3756587c5a88867c299d42f6'),
    'real': ('P0024-Syria-five-market-grain-quality-2020', 'data_instances/real/P0024-Syria-five-market-grain-quality-2020/instance.json', 'ce03b29255b66a0a82782d8e4c676bf453fce023e34b8d42e856f09186dc26d2', None),
}
REGISTERED = ('33b51341929f266e4921b13e890954920c9ffccd5613c7f6c5e447d6e578e2f9', '088c5fb8c01821c839a7ccc5e56bd38118e60a8e3756587c5a88867c299d42f6')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

