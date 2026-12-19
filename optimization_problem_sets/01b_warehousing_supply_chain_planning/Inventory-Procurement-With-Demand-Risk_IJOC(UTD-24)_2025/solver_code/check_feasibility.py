"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0036'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ec6452bbda92b1ef21749f0c195f92e5f95947f083c107d63a2a4595747afc3c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e0ddcebe773c4985c20f280aa0cc64207fa81b4470f3bceebb005f1342ef8605', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '41b9a2d3ed55090233078b8127564892757bdf93759efb56e351ee028e27106b', '8536dd3a06b18e4cc4aedd0aa8003be1c4e84806f4bfcd889a8587f07424c9e0'),
    'real': ('I013', 'data_instances/real/I013/instance.json', 'b5df25348e4c6b09404bd30a1952bafa6ccafaba704231199c6abd53322c6ba5', None),
}
REGISTERED = ('41b9a2d3ed55090233078b8127564892757bdf93759efb56e351ee028e27106b', '8536dd3a06b18e4cc4aedd0aa8003be1c4e84806f4bfcd889a8587f07424c9e0')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

