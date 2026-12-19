"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0442'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '483b9f5d0a70d5b9363b675642685779b62060c0a3340f4df77544bad731452a', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '3dc09f5926def11afd2ff6bf6a6102c1a275ed51bde38249a481644cdc49f3db', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '463780861b649b8afd4b3734c932c7160c5426024861aa891e2176143ddc12f1', None),
    'real': ('openacc_astazero', 'data_instances/real/openacc_astazero/instance.json', '74df3978a1ac2f010895543baf5a5737525353ad94c9153c147cde33494bd030', None),
}
REGISTERED = ('463780861b649b8afd4b3734c932c7160c5426024861aa891e2176143ddc12f1', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

