"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0408'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '34f1d5a47ffefbe60af934724da593df3af009c987bee029c023532e7f5f7ace', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '93b988fc8d46cdf32eb3ddecfe50f49fb6067362a80a8e65fb2a2de7c5d6c226', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b557a43bc3e7fdff5257a3b7cd85709478114c6f31a507b2f78dad90ff11fe77', 'e17bfa6512daac67a79ce29d8f135dddb87f5f02196cdfb87ddbb3e1cf44643a'),
    'real': ('P0408-SP-annual-single-pad', 'data_instances/real/P0408-SP-annual-single-pad/instance.json', 'c92d12aef34e069d6094b9ab312f374a6e2d096bdcdedb4b6c1313f79113aac0', None),
}
REGISTERED = ('b557a43bc3e7fdff5257a3b7cd85709478114c6f31a507b2f78dad90ff11fe77', 'e17bfa6512daac67a79ce29d8f135dddb87f5f02196cdfb87ddbb3e1cf44643a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

