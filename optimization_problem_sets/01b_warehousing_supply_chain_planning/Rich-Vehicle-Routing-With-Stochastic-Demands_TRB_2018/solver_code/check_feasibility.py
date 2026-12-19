"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0497'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f110afcb1a8c80a33aa24d023be232330fc0397efaf0b6742adc58002a59ceeb', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'a4d2cfefe0ce54eca44b20983fabea0e81dcfff0c2df53b36f97f1a721cd52b2', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c9272de599f6ee0873f554c408b7c5ab2a194274c33ae54dccbc4563f7fd5bfc', 'd98c56605ed6da95aae16df707a32d5dccef9382087a3f4b1121ec3a04f0898b'),
    'real': ('portugal_sensor_waste', 'data_instances/real/portugal_sensor_waste/instance.json', 'e484234f37dbb47561b4df77e060a588ffc76a30c393dbd8ccc1cab4da62cd7f', None),
}
REGISTERED = ('c9272de599f6ee0873f554c408b7c5ab2a194274c33ae54dccbc4563f7fd5bfc', 'd98c56605ed6da95aae16df707a32d5dccef9382087a3f4b1121ec3a04f0898b')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

