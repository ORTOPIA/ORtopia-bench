"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0069'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '65dfed8af363caa29d73f1486a58c704bf7ecfbc2f193f551eb8a531398264c5', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2176143451136503938f27bac89f148535f0769fa51d4f81651fb6e661dbd0f9', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '3d61cd9e3c466096d8d27fc31c0c25a95ce57e12485c688c94e91bd055bdaedd', 'f6726f0f0ea70591ade6b663a63922ce8e9330ef3c4d381b855ea187243cedae'),
    'real': ('P0069-Chile-six-unit-CSF-20240703', 'data_instances/real/P0069-Chile-six-unit-CSF-20240703/instance.json', '79efb1138d6dbcf79220f8e8392c0c4095f275ee8b2161ae5b9ddfeef6cc301d', None),
}
REGISTERED = ('3d61cd9e3c466096d8d27fc31c0c25a95ce57e12485c688c94e91bd055bdaedd', 'f6726f0f0ea70591ade6b663a63922ce8e9330ef3c4d381b855ea187243cedae')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

