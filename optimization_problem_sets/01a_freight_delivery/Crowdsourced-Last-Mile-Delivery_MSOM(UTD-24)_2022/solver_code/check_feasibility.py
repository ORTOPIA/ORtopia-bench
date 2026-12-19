"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0004'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '38645511a79f73b00901792997d21e19a5dbef1bb0bc9fb893c9eb00ecf2509c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'be3cbb62b8f349d2a6079ef82ede00ed7ba489983dca2a294282ed79a173b392', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '416d714be4f7b27173dd46c7c9ef0e2062dcbe8bd2afcd03e99367c392f4c8d1', None),
    'real': ('P0004-LaDe-Shanghai-peak-robust', 'data_instances/real/P0004-LaDe-Shanghai-peak-robust/instance.json', 'b68dce19b0557832d9cae3027e610db9a0dd77bc5c3abf49079f9ae187771ada', None),
}
REGISTERED = ('416d714be4f7b27173dd46c7c9ef0e2062dcbe8bd2afcd03e99367c392f4c8d1', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

