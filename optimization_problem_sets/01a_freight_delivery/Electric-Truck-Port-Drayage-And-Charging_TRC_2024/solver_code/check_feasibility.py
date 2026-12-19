"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0163'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '10726a09d55bbe797e413b9aa86e687ab05b8d43f85fda3c69f36364d17bb968', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '85af7e7a4681e53f965ea76b82710a13c724b7d8cc8819b109324e7005ae4840', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '6e1e02f5260126192776bc232bb16be5ff636bdd537a395fe90f4b21bf65acf4', None),
    'real': ('P0163-MAHER-MONROE-20190719-BYD-IMPORT', 'data_instances/real/P0163-MAHER-MONROE-20190719-BYD-IMPORT/instance.json', '7b36e51835a1566189920ec8202fe4e1ca3641d4d701aae4baba83d0d97b47d2', None),
}
REGISTERED = ('6e1e02f5260126192776bc232bb16be5ff636bdd537a395fe90f4b21bf65acf4', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

