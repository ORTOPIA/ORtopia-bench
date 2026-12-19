"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0208'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'aec30f9151b179064c214c464e0c997cf24c2767f30396b10924ee1dfd992d50', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e6cddf0e70208c342413c0e9e0f25224fe998a57339e6d26366a34a7bb4a7d3d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'fb83fa83ed218b1e5f2b1a260a9d97f89ce052714754b4528df21680e8d97aa4', '39160f2b109869781853bf71fa26081df6f0462aed14007f0d8434bad93a6b67'),
    'real': ('P0208-Fazarga-Two-Pump-Station', 'data_instances/real/P0208-Fazarga-Two-Pump-Station/instance.json', '5f40b8b7f8b53f043ade6876773781030ba10d4ddcbedf1f63ca8b45c42a4718', None),
}
REGISTERED = ('fb83fa83ed218b1e5f2b1a260a9d97f89ce052714754b4528df21680e8d97aa4', '39160f2b109869781853bf71fa26081df6f0462aed14007f0d8434bad93a6b67')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

