"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0051'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c336dc1cd6608456e33345b461e04f6af4e6ba06f7e84f1c1b0699763cb57375', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5cd6a28cd6927523cf74a05e561ef6b3879ae1af0c5e47bc40cf2c613f1f38c5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f2f5da67451cb609780323da44243120d3377cd24c72c10f4bf7c6a590ce87a2', 'b03724a526ee7207e739921ac32462cc22c887a69400c5f56f4e0aa19ee734e1'),
    'real': ('I014', 'data_instances/real/I014/instance.json', '4e35db67df9f1d145d6bf4412f12c423e86a4937f9cc15ba5d1f0c567f105d88', None),
}
REGISTERED = ('f2f5da67451cb609780323da44243120d3377cd24c72c10f4bf7c6a590ce87a2', 'b03724a526ee7207e739921ac32462cc22c887a69400c5f56f4e0aa19ee734e1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

