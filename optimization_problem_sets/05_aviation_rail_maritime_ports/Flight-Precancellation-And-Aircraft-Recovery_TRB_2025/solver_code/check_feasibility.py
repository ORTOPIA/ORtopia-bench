"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0080'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '7edebd3e539d5faa8b200e90ea546b8513ff21bca01e9c0c1ac4cccf15eab073', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'bc12e603922c1e4ad4002cf2838ef94550cf9a121b8b80d6eb9abd346c3feb1b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '901fc24cbd222dfe09eca7d30cb68386a29d4d21e705b0852c49367d5509f2dc', '0940e0eb6000074890a96412c21307eacef1ae52ad8588f4b568fcd808dae1c9'),
    'real': ('P0080-JETBLUE-FAA-20230111-0745', 'data_instances/real/P0080-JETBLUE-FAA-20230111-0745/instance.json', 'f15ac18dd302ba7ba35b06031800fe2942aa668b71acea2780f9a68616e55e17', None),
}
REGISTERED = ('901fc24cbd222dfe09eca7d30cb68386a29d4d21e705b0852c49367d5509f2dc', '0940e0eb6000074890a96412c21307eacef1ae52ad8588f4b568fcd808dae1c9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

