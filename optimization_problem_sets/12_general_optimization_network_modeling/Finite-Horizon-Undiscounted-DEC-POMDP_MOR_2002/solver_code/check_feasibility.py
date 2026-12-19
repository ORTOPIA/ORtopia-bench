"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0539'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c17cd3147b281d7f7afeb1cd245735b56d96b97df3d2c231f751b9975de61db3', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '78a06a9ba1dcd9e5dfc8ac41c68b43b8111c8e049295fe4fd74847d5193426a4', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '8aea79550a510797dc287a6838bc621e85046cf97d34f094ef9eb84f77db367d', '000c00c60491711f5f251422bde45f73875b8758ed339cb6800bf48e93606219'),
    'real': ('P0539-TLC-DEC-POMDP-v2', 'data_instances/real/P0539-TLC-DEC-POMDP-v2/instance.json', 'afcff25a86205f58f4dbc55dd28118f89cb54fc66f4f2b3a3db02e7d0636caf3', None),
}
REGISTERED = ('8aea79550a510797dc287a6838bc621e85046cf97d34f094ef9eb84f77db367d', '000c00c60491711f5f251422bde45f73875b8758ed339cb6800bf48e93606219')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

