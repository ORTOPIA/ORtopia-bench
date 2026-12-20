"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0034'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '8604db0a59902cc573c6685e74fd139ec176672d3ec5fa87b89ff95101970ef1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '977ebef69e4ac4c8d6c518cf0c885f33c80875f558418698bd45d3cc49217a5c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '60ffdf24054405d0e621a0ef01ed0ce853499832601b76320438ab059b0df789', '0aec460b38c28e8e11666bd9897ff1e20fd57cbc2fffda1693067d94061c6e23'),
    'real': ('P0034-South-Germany-HRS-380kV', 'data_instances/real/P0034-South-Germany-HRS-380kV/instance.json', 'd637f469abce1a808a34401e30feda525d080051593d8ae69f6b24d79f0e82dd', None),
}
REGISTERED = ('60ffdf24054405d0e621a0ef01ed0ce853499832601b76320438ab059b0df789', '0aec460b38c28e8e11666bd9897ff1e20fd57cbc2fffda1693067d94061c6e23')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

