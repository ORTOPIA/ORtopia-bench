"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0435'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'aa68abb9fee826b051d1456654696c277630b3a12f540f2c6285760d17621287', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1c458a1a11bc2c926179b838b48a65c50671f6a4c9d379ccedc9a02d0f91aab6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '9e0bdf29d3794f85bf8022f95c42caf3d28e635b30692f7e5d10f694b6e4ddb3', '626f290bf04f99e36fec9f1702813f31e04794ae101cc06544f32491907bab74'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'efa06b8b809e746fb25b4f0a275c6b43deb93d97d5940d6b1558a7ff91e3dc22', None),
}
REGISTERED = ('9e0bdf29d3794f85bf8022f95c42caf3d28e635b30692f7e5d10f694b6e4ddb3', '626f290bf04f99e36fec9f1702813f31e04794ae101cc06544f32491907bab74')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

