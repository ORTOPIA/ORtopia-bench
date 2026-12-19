"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0516'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '37b22dcc97106abaf5ec0f2c438df058f2e7c1fcec36dabaa130a49a277b5b5e', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '526c16730ad6811b26f2a62eda8f276ec6b20b136f881bd4627553ea2e55a63e', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'b464698dfacba6e343708e65944ff36b3a010c4e7c89e2cbe766c99c77c6c178', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '92e25e87386734c04e47e589ac1815ab6b83f9f67dc1b82cbee42137d9da7581', None),
}
REGISTERED = ('b464698dfacba6e343708e65944ff36b3a010c4e7c89e2cbe766c99c77c6c178', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

