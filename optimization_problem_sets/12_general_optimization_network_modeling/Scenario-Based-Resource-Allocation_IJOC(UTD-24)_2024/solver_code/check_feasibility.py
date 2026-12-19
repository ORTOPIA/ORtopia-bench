"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0060'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '31eea605ec3ffd72d8ff0b934003b96b10e56a0d887d8ea50d99bffa07e51da4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '90746d20fc3e42563bc5087e7d91988ec79f539e45e5611fa6555271ba4b8a52', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c4cd4962f31f11916b425b9a1d607486b2a78d0da294ed2407cefdf76ced5172', 'e53a1c5e708bb836c3d07f127fa2514a0556d99eda758aea205563ab8ad577d7'),
    'real': ('P0060-MARKVEND-TRIO-28837-199-5902-7120', 'data_instances/real/P0060-MARKVEND-TRIO-28837-199-5902-7120/instance.json', '41e33ae92882a3c09f6a0dc681f69be762e7e8290eb3d953faa259c77029dd89', None),
}
REGISTERED = ('c4cd4962f31f11916b425b9a1d607486b2a78d0da294ed2407cefdf76ced5172', 'e53a1c5e708bb836c3d07f127fa2514a0556d99eda758aea205563ab8ad577d7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

