"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0179'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '1f0c3611d592d162917ff09cc08872792174ded15000c7d1ca6109028773e30b', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'f65192af5703290ad2f29e33de634b9c6f96fb1b330d33b8777a2ce2c299cae5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '51f89218350646e69418bb5ef6ec7ce9b9d49d9ce467cdda74430eae2857d3bb', 'c6448b80503b6edeba178c064dbf68f296a8ca11fbab1530cea96d2c00f7b128'),
    'real': ('P0179-BTS-NEXT-SERVICE', 'data_instances/real/P0179-BTS-NEXT-SERVICE/instance.json', 'baca51bb389125dea69f1fd7368903e54f3cbe76fc7f3440862e5669a838a8f6', None),
}
REGISTERED = ('51f89218350646e69418bb5ef6ec7ce9b9d49d9ce467cdda74430eae2857d3bb', 'c6448b80503b6edeba178c064dbf68f296a8ca11fbab1530cea96d2c00f7b128')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

