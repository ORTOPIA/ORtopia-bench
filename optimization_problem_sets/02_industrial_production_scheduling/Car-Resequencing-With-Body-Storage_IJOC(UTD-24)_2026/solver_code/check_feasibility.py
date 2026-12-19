"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0020'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd16a1fb5862acc1aa1e1a4ec49cd35613bf8192656343c225469069812b3910b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '9b65d30d2a425bcc0953c61c8ae088de2b0b4eb46c9d15388408c1d977b99b0c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '027b34809b867fbbb5c94ea8fdbf7823ac8b9d862cfc307e89108fc33283e92c', '6ed27fc2381bed33fc48442d045062fffc3c58ca7d3de9c5cbe98621badf202e'),
    'real': ('I012', 'data_instances/real/I012/instance.json', '0ff9f917c8eaa09c39e64a1acd840695e8e9eee18b466631579563093b5870a3', None),
}
REGISTERED = ('027b34809b867fbbb5c94ea8fdbf7823ac8b9d862cfc307e89108fc33283e92c', '6ed27fc2381bed33fc48442d045062fffc3c58ca7d3de9c5cbe98621badf202e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

