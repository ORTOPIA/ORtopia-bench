"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0429'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '2c8d147f8ff8f454b8c51476e0af7f1f8e9f3fe7061a19f920ef73081536b74d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b1c66762bc5379c675481de8f50f2785c1874081dd6594a6ea7311834b423b0b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '61cb4191c8a3152771f3227ae198610342c60329bc03128dce3a39c576792237', 'b3fb536337096a42268d3c93b7c9ff5ce2fb7f148069b573bf55b9d7abe5edec'),
    'real': ('I016', 'data_instances/real/I016/instance.json', '2b6dfea299a412abe09e75660f05706d2dd94b671379cb6349ed12609e3af81a', None),
}
REGISTERED = ('61cb4191c8a3152771f3227ae198610342c60329bc03128dce3a39c576792237', 'b3fb536337096a42268d3c93b7c9ff5ce2fb7f148069b573bf55b9d7abe5edec')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

