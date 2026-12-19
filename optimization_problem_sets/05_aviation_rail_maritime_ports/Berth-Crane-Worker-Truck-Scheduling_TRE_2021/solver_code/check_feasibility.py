"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0206'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'b820d44e78c585e61c66bc464be6dd1f2e5eec0934ce859dbf198e5cb90ef204', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7fca26a046173aa9dc2efd166fc2eb78c3fbad8d46f831ae24b26adddfb2e0b7', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '62275926cce1193aa05ab6c5a53dcb36f3431179b4ec341b2dd21b76ba27ddbe', '246b419a7fec2606fcd996312cc26707dbfaa2d7da9bf6941a2e1bd619b0fce2'),
    'real': ('P0206-PAS-OEL-BLESSING-1139D', 'data_instances/real/P0206-PAS-OEL-BLESSING-1139D/instance.json', 'dd11f4953d14d5365ab7fa7070d7ca3118799ec6f2f4b9bb3794a763e0022d87', None),
}
REGISTERED = ('62275926cce1193aa05ab6c5a53dcb36f3431179b4ec341b2dd21b76ba27ddbe', '246b419a7fec2606fcd996312cc26707dbfaa2d7da9bf6941a2e1bd619b0fce2')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

