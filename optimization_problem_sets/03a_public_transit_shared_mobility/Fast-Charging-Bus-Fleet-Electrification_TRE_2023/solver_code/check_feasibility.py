"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0159'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '94dcc4330bd729cb862718ddc95bc48bb03563e02462bd4f9bd9bb52961b6bca', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '20695ec79907ca1dd4174ee040e5d680fe84ed77d3b6fb744cc2e54405bf0ad2', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '1c744046114d9ecfd1018cf144648c34de7538c785d07b6b07bb908d542725a6', '41bb0e0f1b70770386351b8c82155a72df2dd59c34ce0cf4927c6508e7ce3841'),
    'real': ('P0159-Minsk-Kira-Electric-Headway', 'data_instances/real/P0159-Minsk-Kira-Electric-Headway/instance.json', '63d993aa658e512cc6cd5a97f1613a8bea1d17579462b79b500b29beabb66a09', None),
}
REGISTERED = ('1c744046114d9ecfd1018cf144648c34de7538c785d07b6b07bb908d542725a6', '41bb0e0f1b70770386351b8c82155a72df2dd59c34ce0cf4927c6508e7ce3841')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

