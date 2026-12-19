"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0439'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9a423add895d2d7ca4b3b7ba28b0010e556a88c0ff4cb6a00ea1afeee8b65327', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'fd8045f04420eda2a80933360964ae7c1c2df616e0df75cc54113f83381989e1', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '48dd70212560b4c81cb9ed138cabe85c0fb62e68f591bed65f63d1083b39dcb1', None),
    'real': ('polish_offpeak_regional_scacopf', 'data_instances/real/polish_offpeak_regional_scacopf/instance.json', 'eb4b86b5224d817b8919c2b1475f570c9046417a3baaa87f57d58751e951de7a', None),
}
REGISTERED = ('48dd70212560b4c81cb9ed138cabe85c0fb62e68f591bed65f63d1083b39dcb1', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

