"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0077'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c552e123151a94e7fdd785e60bf3cfd60383ef7e6165d5981c9b36acef571b21', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e87582ad971312264aa1de9b0faa60f9f3be3b5b71d4a55f1c8b4497d6fd3e71', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'bd669de225f0da53f25431b36826c120a8a8eeb029ebb0f426168eab7a0b2744', '92e3c2a19bb5a950cabc3b0eeab496617617a43c76783e8c7dfe60b3738fad07'),
    'real': ('P0077-REAL45-R3', 'data_instances/real/P0077-REAL45-R3/instance.json', '50d494b7509365b230eed42b9ec35a629e6b674d6465d70c5b09c8d61441f157', None),
}
REGISTERED = ('bd669de225f0da53f25431b36826c120a8a8eeb029ebb0f426168eab7a0b2744', '92e3c2a19bb5a950cabc3b0eeab496617617a43c76783e8c7dfe60b3738fad07')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

