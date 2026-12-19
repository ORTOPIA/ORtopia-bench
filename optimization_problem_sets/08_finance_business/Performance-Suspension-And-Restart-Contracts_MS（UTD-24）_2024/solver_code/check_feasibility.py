"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0512'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '4276894b9e4dd9d46038209a50569d1a856e39eeaa699f627a6e7eaed7bea5c1', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'b8843139cca3e73830f0f4e1c0562c84b50cebe7841bc123aa826d2b644ab461', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '4bba9250bf782e7b5bf1a3a5227cae795f5e18b2d1352f0209273d3d7eefcd8c', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'fad36b1adb0558f2a760e1bdac0f072693073d4b73c65fce5bf2097c30b62647', None),
}
REGISTERED = ('4bba9250bf782e7b5bf1a3a5227cae795f5e18b2d1352f0209273d3d7eefcd8c', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

