"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0189'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '272ca5580fc8238475db5a93b65ce23271445132ecb8d3b8bde483d1f066db8a', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b4abfb9a8b5ef8079ab2280f292a9c2af593d3fa5f4bf9ff9548c7810453e0f9', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '9aa5e48f6d529a6adb60ffc1f3ce61c1ae3edf4e0e1cf0f3955fddb8f829f84c', 'cbe7192a49143701f1756cafdd136a330377cb2909526f9de2d95f5d4575e982'),
    'real': ('P0189-Campinas-moving-rendezvous', 'data_instances/real/P0189-Campinas-moving-rendezvous/instance.json', '8b0c86e0005a6189d58eaa4c60d9ed66190dc0e26f8dea50f09d8c9379764533', None),
}
REGISTERED = ('9aa5e48f6d529a6adb60ffc1f3ce61c1ae3edf4e0e1cf0f3955fddb8f829f84c', 'cbe7192a49143701f1756cafdd136a330377cb2909526f9de2d95f5d4575e982')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

