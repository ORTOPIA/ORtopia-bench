"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0151'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '586ad56c1c5de0e6208ef0a05fcf70141cabe1678e1221276beebc0a1468713c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8a560428793e221c00b96753d85221b1ccc565db5e5d4ebedefca0c3461f6633', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7339ed3f50224b38bf42f406a2f95ecf70d2fd73085e4dcdb046516c99e7be16', '055107d1280ded7e87e7341b5b28372c0c8024e7d12bd74b624f106cb6738a6c'),
    'real': ('P0151-DLR-BANK-LEWISHAM-2023', 'data_instances/real/P0151-DLR-BANK-LEWISHAM-2023/instance.json', 'b593c0d46b53e0378b4af6d2f51fc6657ffa20761d6c01b12ee9c15247a3fcdc', None),
}
REGISTERED = ('7339ed3f50224b38bf42f406a2f95ecf70d2fd73085e4dcdb046516c99e7be16', '055107d1280ded7e87e7341b5b28372c0c8024e7d12bd74b624f106cb6738a6c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

