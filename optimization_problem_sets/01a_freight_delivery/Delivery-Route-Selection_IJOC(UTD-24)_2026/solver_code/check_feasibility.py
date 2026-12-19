"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0433'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '3630c5f7019a7acaeee56e9aaf9a883a26da9d57b8079fee180b0cbdea8ad6ab', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1dda27e20c064db92f89dd692da132d999c497317947a6585e13ebef1d059e38', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0c8fe042057cfcbcc683f2a39244c1446f9ff85b09cef33f4ba76b56b5a1d3bd', 'cce31f65f66a09443f2be0cae9e3c6b2556a8f0c8ed6a661fc12fe3057df64f5'),
    'real': ('P0433-REAL45-R3', 'data_instances/real/P0433-REAL45-R3/instance.json', '5ecbfa35f7cf471d0ded8da48401f19c6c1cf376a854a7a83ef308823f82c1f9', None),
}
REGISTERED = ('0c8fe042057cfcbcc683f2a39244c1446f9ff85b09cef33f4ba76b56b5a1d3bd', 'cce31f65f66a09443f2be0cae9e3c6b2556a8f0c8ed6a661fc12fe3057df64f5')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

