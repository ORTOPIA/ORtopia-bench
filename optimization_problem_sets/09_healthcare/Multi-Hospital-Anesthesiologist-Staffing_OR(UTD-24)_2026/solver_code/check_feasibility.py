"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0025'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4af02c82bb8a0f0a2917e141453d978346ee24974e1165dd3c797ef3e531d485', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd935eddbe7569257a2a9a8d2460527543aae3213c6f1bb04d117e98d0f99e5a4', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '30f2998d6080c929017e6c1b95a74f03c82a777ad6402cda762d8d8f559b5ced', 'c434a6b33fdef3d41d396310cfe3bb28d49866839d1a9dee478e0909e782233a'),
    'real': ('P0025-REAL45-R3', 'data_instances/real/P0025-REAL45-R3/instance.json', 'd7488eb9840b4f816fcb79d51cc307c241b5bbfa7a801b1ebf87291a97abbc95', None),
}
REGISTERED = ('30f2998d6080c929017e6c1b95a74f03c82a777ad6402cda762d8d8f559b5ced', 'c434a6b33fdef3d41d396310cfe3bb28d49866839d1a9dee478e0909e782233a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

