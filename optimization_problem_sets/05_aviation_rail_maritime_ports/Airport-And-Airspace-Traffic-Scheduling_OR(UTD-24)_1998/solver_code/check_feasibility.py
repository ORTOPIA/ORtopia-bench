"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0071'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '10f72b98716aea68b4fa0be1cf4f1a126d0c61c8447424d8d01abf21ca5d1cd1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '613ced7c3843eaf462ebeea4dfba3ac4f5f252b42dceacc3cb087d289ec0a5e4', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '4881317f72307729c637526405d47ad8159e594a5b75241b3d26feeba42e1a87', '8b5c7523e192c9caedf9f265f7a46548ecce787e2034d40c61fd52aafa8346e0'),
    'real': ('P0071-REAL45-R3', 'data_instances/real/P0071-REAL45-R3/instance.json', 'f836e49d9f9d6c0657a9fa756920939303cb2ebd2f825a0ef71649bef3ee75a2', None),
}
REGISTERED = ('4881317f72307729c637526405d47ad8159e594a5b75241b3d26feeba42e1a87', '8b5c7523e192c9caedf9f265f7a46548ecce787e2034d40c61fd52aafa8346e0')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

