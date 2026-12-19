"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0078'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '34a367cfb5d52201599a14dbd0bbc511c950903fb838afe15036225b76394337', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '894686d48368d1e963aca1cadc30466e1493132400d91f3b25b026644247484d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'af3229f0cd832e4e86e1096721eb67fad2d61379a07ea3c794ad0365e0fe86a6', '6d37c500ce7f279059f6205cde49e23f720b7d187fd41d0bd82cb54f29556c0c'),
    'real': ('P0078-PL-20190513-16PROV-24H', 'data_instances/real/P0078-PL-20190513-16PROV-24H/instance.json', '3baa32d004ed6be2467c16036c0f4bdd874466a4b178cf3c9640c7c52341dbcf', None),
}
REGISTERED = ('af3229f0cd832e4e86e1096721eb67fad2d61379a07ea3c794ad0365e0fe86a6', '6d37c500ce7f279059f6205cde49e23f720b7d187fd41d0bd82cb54f29556c0c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

