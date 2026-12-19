"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0476'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '12b6c4964cb4fab97b36fedc9d0d4ae2b44fe81668e2a430d4f5c48de9e3b487', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'dd977e6e3a30a26888e1d66e936192c56737b344748b9fc2137c0f0ea7021bfa', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7a645210e67ea674208bf36d465da39250c085ea73cd26e4c8c02a666c4928ec', '75283e83855c8852bdeba009f845d270007efd7a3c6f836f672f2be4deb70996'),
    'real': ('P0476-TriMet72-coupled-forecast-v2', 'data_instances/real/P0476-TriMet72-coupled-forecast-v2/instance.json', '95bdbdecc8810003521da54f708b476fe0c21f0c965c6e24682e3c981646dd5b', None),
}
REGISTERED = ('7a645210e67ea674208bf36d465da39250c085ea73cd26e4c8c02a666c4928ec', '75283e83855c8852bdeba009f845d270007efd7a3c6f836f672f2be4deb70996')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

