"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0182'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '17a97f1263ff99b3c0e9c6d28e7ce4e6e4780dc6a951384b99addba0121b76e2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5c17d8ec9bd6f921be3d959e45c0b621a720e32bd4afcb45465a21e9f4bf2785', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'b1864d794f515f24126c7d8f0433efb10b0fe837775215c0f5970c2da7aefaa8', '007af025ae55fc549b5997f04e13d8844f33a4c35d5fc3ad4cc4071e88610753'),
    'real': ('I012', 'data_instances/real/I012/instance.json', '180b873ffe3e8dedeae525c1b53c17d166df8ad0f5a02d676916452c19d6bfc8', None),
}
REGISTERED = ('b1864d794f515f24126c7d8f0433efb10b0fe837775215c0f5970c2da7aefaa8', '007af025ae55fc549b5997f04e13d8844f33a4c35d5fc3ad4cc4071e88610753')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

