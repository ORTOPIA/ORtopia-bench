"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0431'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '270737a539fb82810a61fc45f6b1873f825ef01a24433f1c43422eaec4fd9bef', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '17c236bc3745aa8d389af92d83776cf3a7b37dfd21791c35ab56f4a5f80352a6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'e5e0e7aed898c121c835e96ccd36b17dc56613d02180135493c1072caad5c9c9', 'ba237ab267680f54b48b33ee3055230f0ed7a5868dfd8a4b4ac1034cf3bf9fb5'),
    'real': ('P0431-Hangu-three-class-busy-hour', 'data_instances/real/P0431-Hangu-three-class-busy-hour/instance.json', '80b310e9408df634a11335e97e240c7c545d2c26a241d7e2c736938c1dca5098', None),
}
REGISTERED = ('e5e0e7aed898c121c835e96ccd36b17dc56613d02180135493c1072caad5c9c9', 'ba237ab267680f54b48b33ee3055230f0ed7a5868dfd8a4b4ac1034cf3bf9fb5')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

