"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0496'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '2d67b54be1c639fb6284cc3790f757cfea1af092e80d4cb6eef3cbe69e3dcac4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '088679f0738cc9185f7c4de02b4aa332ef0344d2e6d98b7288b618f16ff4df79', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '625ca5ec21f9f9fd767abf1cf54dae1d3c1556948d8f7b0a82883c6d8fea966c', '738debde7def019a7a7d1ffda5511a4c440b2b907ee74d6162bb0f3910bbabb3'),
    'real': ('barcelona_stay_capacity', 'data_instances/real/barcelona_stay_capacity/instance.json', '48960a164211a507772d143be2d42588d11a3c534bf22cf6e123e9d06258ce64', None),
}
REGISTERED = ('625ca5ec21f9f9fd767abf1cf54dae1d3c1556948d8f7b0a82883c6d8fea966c', '738debde7def019a7a7d1ffda5511a4c440b2b907ee74d6162bb0f3910bbabb3')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

