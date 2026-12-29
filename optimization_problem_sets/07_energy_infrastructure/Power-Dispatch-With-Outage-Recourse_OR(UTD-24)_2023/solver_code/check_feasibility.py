"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0210'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4a03f67525829f9e6be456dbed9db17d57a032681eeb4b44f322880757a71774', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e1378eaee5142695f798c06dfd2994adfd06d58a2e64379c32888f1c93c87033', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', 'ee4876628bb20bcb40937ae6c73294b40f58a7d34f8c31e197ad4effe3e2edff', None),
    'real': ('P0210-ERCO-20250617-PEAK', 'data_instances/real/P0210-ERCO-20250617-PEAK/instance.json', '542856088c3cfaa85a04ba253154e79e7211bb9e4aae93d64390fc014d44b1e3', None),
}
REGISTERED = CASES['large'][2:]
ROUTE = 'single_bus'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))
