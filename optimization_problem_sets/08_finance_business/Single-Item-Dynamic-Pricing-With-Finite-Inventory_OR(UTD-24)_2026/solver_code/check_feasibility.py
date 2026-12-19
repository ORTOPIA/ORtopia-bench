"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0466'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6b195ea83b322974074f16aad745299958ce40b0c2e025ef20352b71dac9f73d', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '88b56cc42c8591f8eda8d75520f35b061f3b633bf118158e274b06f04065a8f3', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '8705858b27da439f2cda0ce977446c94a5700cdc792912d0e4853a44ce999630', '5ee356508b940f80e75a9d316e1b6b17d8dcfc69785e12da4459a111be2f7f05'),
    'real': ('P0466-REAL45-R3', 'data_instances/real/P0466-REAL45-R3/instance.json', '8428ee88501ee5dbd343f30f1d5db974638ca023bc93ef2876478e6538cf54e2', None),
}
REGISTERED = ('8705858b27da439f2cda0ce977446c94a5700cdc792912d0e4853a44ce999630', '5ee356508b940f80e75a9d316e1b6b17d8dcfc69785e12da4459a111be2f7f05')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

