"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0487'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '780dbc90153f0f12802beb1b4f83cda1822396b38098d37463de50dec940229d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '3b36ef76b1c0af6942b0d246dd88b896a2aa55f9a7bdf1b33755ad79084b6855', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ce145d2ef166e18c14201990ea5f533fd9580b0200c54151beacae31d5cc1f37', '8739c76e681f900923b900c9df0ef75cf421d39cabb54650c4b9ad19b6a76d85'),
    'real': ('P0487-FOOD24-30-PERIOD', 'data_instances/real/P0487-FOOD24-30-PERIOD/instance.json', '25dc2e0f91cec4fa3a3a6a7c9aa1045ea4bc7c12e9ca1afc4314257407c50210', None),
}
REGISTERED = ('ce145d2ef166e18c14201990ea5f533fd9580b0200c54151beacae31d5cc1f37', '8739c76e681f900923b900c9df0ef75cf421d39cabb54650c4b9ad19b6a76d85')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

