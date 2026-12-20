"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0444'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '971b183b6480e6f51fd4fa03d8612c52686e40becd9560534a50a8610a3f4b3d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd7a7f851c2b50d9401bcf7fcc3c244384f8bcc45bc42ed357884fb26d022a830', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd00f8464aeb061f83349cd409904985d32ed1028c1eef45479aa96ac1be54416', 'ac17e1d123bc76a4e444586f56fae8bf0228a77ff2e87419304ba0b4b4878acb'),
    'real': ('stb_two_hopper_types', 'data_instances/real/stb_two_hopper_types/instance.json', 'b714998df47f7c109efd39667476a7eead32604d12b70346db03bb40344b806f', None),
}
REGISTERED = ('d00f8464aeb061f83349cd409904985d32ed1028c1eef45479aa96ac1be54416', 'ac17e1d123bc76a4e444586f56fae8bf0228a77ff2e87419304ba0b4b4878acb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

