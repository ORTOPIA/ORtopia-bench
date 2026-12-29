"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0464'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd21f52d65b8512faad35ac36490349ecb31aba0415731ac13c6551f19f3a0837', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '488fa4fd77ca14c841c4905f6cd76944ffebfe4d8bae23c9fbd8c6183ecc9330', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '77d1e55eb6fb6519e4bdcd75bb8efcd09d7de3ef01374ba028424118ce97a835', '1677dbbdd8c79efdc5f7267603ec40305bdf15b5ae58eb2705de6b587a594fff'),
    'real': ('P0464-R2-TAINAN-MOMENTS', 'data_instances/real/P0464-R2-TAINAN-MOMENTS/instance.json', '33806c59c6e602ae3cecd2ff3f2f06778e608971f14ef158ca59404f43197b24', None),
}
REGISTERED = ('77d1e55eb6fb6519e4bdcd75bb8efcd09d7de3ef01374ba028424118ce97a835', '1677dbbdd8c79efdc5f7267603ec40305bdf15b5ae58eb2705de6b587a594fff')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

