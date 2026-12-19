"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0184'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '880e4c3ebb6331b93d1418736be9950c8b64ac965f1ce3ce281b27b1b1c02460', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e4c73c0d993741e1d0d687ffd692703a5f3f98c6e01c020be23e7b8bf2c8dd69', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '8bc5eb17f48421cab9d581d5979d90be2489767ff49e0c58020930f4081682ca', 'd7f934832bf29c606357f847aac8d98c9e3b378558f384bab6799ab61bec4e3a'),
    'real': ('P0184-DFF-NORTHLAKE-399W', 'data_instances/real/P0184-DFF-NORTHLAKE-399W/instance.json', '51f31be21997fc793769c0c594ebf5713161c78d095e27212eb9bfb3f2047d32', None),
}
REGISTERED = ('8bc5eb17f48421cab9d581d5979d90be2489767ff49e0c58020930f4081682ca', 'd7f934832bf29c606357f847aac8d98c9e3b378558f384bab6799ab61bec4e3a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

