"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0174'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '33dc4b118cbdd8c4d582e5ea3f6a668d4c8577c0d086118019838f36e7717349', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6940ba1824577aa9065e359195af902243bbfc06161681531fd87c44a2f3990c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '37f50a8039668f196d659f7bec166d7475b3800077eaa40e1220d2ceeba3a6ab', 'b310d5409b5a9be3ddb5a2b1cd87b037058672b0f8033a69f9b7d2d6372b1803'),
    'real': ('P0174-HAPPYCHIC-0214-132885-Z1', 'data_instances/real/P0174-HAPPYCHIC-0214-132885-Z1/instance.json', '50e4357abf028a2da6dadd058fe1b9f177b9ebd0bf071f35b89dab7526996a9a', None),
}
REGISTERED = ('37f50a8039668f196d659f7bec166d7475b3800077eaa40e1220d2ceeba3a6ab', 'b310d5409b5a9be3ddb5a2b1cd87b037058672b0f8033a69f9b7d2d6372b1803')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

