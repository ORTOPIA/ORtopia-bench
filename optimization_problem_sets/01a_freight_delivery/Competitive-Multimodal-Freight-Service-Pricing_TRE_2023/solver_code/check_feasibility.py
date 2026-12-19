"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0028'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a0656d8ef2aa93632550055b6f4c24a40bb6ef048e7333428986937336d432f7', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '345a49ca3b07ac1ecf0e4900b14d079ae4d30183cd5b6fa36bfb95861330093f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b6727d5b6f10604be4c37848bfd714e69348bc866e0b054ef42c4ffd9b4ffdd0', '931a45c2ef5373caaf556547cd945015e314f11813aa856a5323f4202008597e'),
    'real': ('P0028-Guarulhos-Frequencies', 'data_instances/real/P0028-Guarulhos-Frequencies/instance.json', 'd2cb723fbc5ffd66ac2185bec0b8e0f609dff55737feb1c26e4fd70efb2c76c4', None),
}
REGISTERED = ('b6727d5b6f10604be4c37848bfd714e69348bc866e0b054ef42c4ffd9b4ffdd0', '931a45c2ef5373caaf556547cd945015e314f11813aa856a5323f4202008597e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

