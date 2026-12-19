"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0027'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c4d5ddc3f8c7ca8db2d61005a04fa4b0d4659e590e2af3dd88b66ba0c2e55d1a', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'cfc736f7bbea6e88bb7b1d152fbb680cee67177ba38eb00d3284067722375bdb', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '88473ece64dd563f1e593ad6f61df730d6bdcf3801d9cc8e23ce416a565f26ce', 'f84e85b98225efe1d8e5bfb3948c249c4f4eabe8e4084a56ab005eed514f06dc'),
    'real': ('P0027-Manhattan-five-hub-peak', 'data_instances/real/P0027-Manhattan-five-hub-peak/instance.json', '7e8e64a95cb69306f07ba61b96cefeca4e4cadfb52b77c14603663b36bba5d99', None),
}
REGISTERED = ('88473ece64dd563f1e593ad6f61df730d6bdcf3801d9cc8e23ce416a565f26ce', 'f84e85b98225efe1d8e5bfb3948c249c4f4eabe8e4084a56ab005eed514f06dc')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

