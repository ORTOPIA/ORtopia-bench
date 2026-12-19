"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0353'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '26cc4bcfba5d3e1af8a47be4c5b817ca74a07cebfaab30b95b85369b5448683a', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '64568bffb61cb3d471dd09212f3cd84561cb3088d535463f712cd6162888d45f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0abc79adccb7e147680178bd73bc008b65edebb284dedf00ecdb2827f54cddb1', 'a57c8030a5f941e297d66fe4837cdcd44f9c64061c9851312ccfdc33fa521cbb'),
    'real': ('P0353-Hankou-BeijingWest', 'data_instances/real/P0353-Hankou-BeijingWest/instance.json', '28132a414a83444baead29e5f21ba2bbb2df11a613932a4368b96ac425acf59d', None),
}
REGISTERED = ('0abc79adccb7e147680178bd73bc008b65edebb284dedf00ecdb2827f54cddb1', 'a57c8030a5f941e297d66fe4837cdcd44f9c64061c9851312ccfdc33fa521cbb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

