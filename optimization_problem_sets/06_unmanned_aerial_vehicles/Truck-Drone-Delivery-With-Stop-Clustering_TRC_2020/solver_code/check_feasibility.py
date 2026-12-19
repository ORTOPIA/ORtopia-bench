"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0085'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '02fc64fb553348c168759720b26b37b4cb1b573b8035baa65436f9eb4a700756', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd62a8a42b06fa4dfcb2cdfd8b144c7b4935ff11968895ebdb3ba51b9d5930b9c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '44ae91f91ca2e34d47ae1b26605768f173e06eccd3b3d9e007be02f1f35368ec', 'f5297e05cfbdf2e77fc39aaf791a5923d063a6c8c8f8d09d36bcfc77a0827288'),
    'real': ('P0085-REAL45-R3', 'data_instances/real/P0085-REAL45-R3/instance.json', '86c9ffcb2fa8d99e02501f75aa41dd2bfd650f3f0b1888072c7c5a2ceeb4dd7d', None),
}
REGISTERED = ('44ae91f91ca2e34d47ae1b26605768f173e06eccd3b3d9e007be02f1f35368ec', 'f5297e05cfbdf2e77fc39aaf791a5923d063a6c8c8f8d09d36bcfc77a0827288')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

