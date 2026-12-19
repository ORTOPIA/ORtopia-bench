"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0521'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '661f0b8c23420dfe1d4c4c49e4b1d52c9b498bb4821426525e86ac630d3630c1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b1e9c04938e2d0b1d9af678b102c522b36fdba5d8a46730bdf7403f64ab6e5e5', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'e29837e5d20abd39fc1c9146474a0069485fad2f9d778c8fcdd03db309c3d5ba', None),
    'real': ('olist_hourly_capacity_20261208', 'data_instances/real/olist_hourly_capacity_20261208/instance.json', '94eefcdf44e341cec3cb47d35d760e91d31c00f67baa54fa5098228c1579bfa3', None),
}
REGISTERED = ('e29837e5d20abd39fc1c9146474a0069485fad2f9d778c8fcdd03db309c3d5ba', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

