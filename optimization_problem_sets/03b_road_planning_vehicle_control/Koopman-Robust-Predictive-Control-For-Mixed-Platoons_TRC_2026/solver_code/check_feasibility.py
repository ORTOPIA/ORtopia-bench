"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0480'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '634377dc8320d36e50bba66e2545c013496f4bf0e2845a971e9af11a0114757f', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '3bdc43628934130d48ac1bedbc774cc96cd06be01152bb9a4aea2ad3556d1ddb', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b8b5dff93611715741081fa2aa8ebcf8c442f06efade836fe497acc69c1ba646', 'd27e0a89218a5858673da754a5459136032d43cf4fc177cf719e693b7072d8c0'),
    'real': ('P0480-Tucson-C-Mixed-Platoon-Hybrid', 'data_instances/real/P0480-Tucson-C-Mixed-Platoon-Hybrid/instance.json', 'ac4980733a8b5479530b7cf31b7b88bf37ab065aa78aa9ef069e7efa24c7e35c', None),
}
REGISTERED = ('b8b5dff93611715741081fa2aa8ebcf8c442f06efade836fe497acc69c1ba646', 'd27e0a89218a5858673da754a5459136032d43cf4fc177cf719e693b7072d8c0')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

