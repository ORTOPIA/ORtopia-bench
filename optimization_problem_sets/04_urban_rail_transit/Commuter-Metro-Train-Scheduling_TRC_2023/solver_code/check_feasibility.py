"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0154'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd96af28dc714a47e4c9346439d91141b872ef8e80edb64a0d107f36fbe32a815', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '0c0b40f97fbea29f5818c4c84edec8e9af3d23a4bf6392af5c50cd96a88cc6c0', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '58a41bc25be4fa560eb1728d2827491d08146a11f9b5a0c183987c0aedc857f6', '3c847f24daf05d6b66740dbd8283260b14fa9ed759600c238f4e24bb0f6820db'),
    'real': ('P0154-Beijing-Batong-Line1-westbound-operator-2018', 'data_instances/real/P0154-Beijing-Batong-Line1-westbound-operator-2018/instance.json', '85381a5f06f75e5b8083567fc7ebe574a39de41bd726dc65f34be449ca927379', None),
}
REGISTERED = ('58a41bc25be4fa560eb1728d2827491d08146a11f9b5a0c183987c0aedc857f6', '3c847f24daf05d6b66740dbd8283260b14fa9ed759600c238f4e24bb0f6820db')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

