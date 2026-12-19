"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0199'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '1a2fa370dd2508e5932b931c95ed8ac2c771ff0869be895d741146a051342a82', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '97f5e77ada04e03b12fbb295ab2aa6d17cddd7a584ab27fbc9a880763cc8cde9', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '14e83b1f4d3accfc778ab2db801a74731727a7de450936238b1014d850c7c3df', None),
    'real': ('P0199-REAL45-R3', 'data_instances/real/P0199-REAL45-R3/instance.json', 'a514cd915a296188e5c2f30a2487b395953e317d9c217239bda4cbb919e7347b', None),
}
REGISTERED = ('14e83b1f4d3accfc778ab2db801a74731727a7de450936238b1014d850c7c3df', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

