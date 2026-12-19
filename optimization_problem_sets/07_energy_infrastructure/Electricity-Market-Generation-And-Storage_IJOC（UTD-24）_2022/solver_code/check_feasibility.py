"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0013'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'cfd092e26042a8830639bcabc98bce0295b32f963ac3aeaf2b92feb944e4d3a7', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b8c12cece01e13ffc4fad4946dbd7cf47a8b26d6c2f5a078be458c6cef855191', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6b487aba8b786ab7be08654fde55f3ffb8900de7fdabdbd32a9162c3128ea0f9', 'e95f97b8df3b096e0b8cb438ad567a5cee74cf8c88500a352587bcd40ef12b1d'),
    'real': ('NYISO_APR2024_NONOVERLAP_48H', 'data_instances/real/NYISO_APR2024_NONOVERLAP_48H/instance.json', '0704efd13708c4273c3b666e64fbbe3bf90a074c868d83db11f8339f9f6156af', None),
}
REGISTERED = ('6b487aba8b786ab7be08654fde55f3ffb8900de7fdabdbd32a9162c3128ea0f9', 'e95f97b8df3b096e0b8cb438ad567a5cee74cf8c88500a352587bcd40ef12b1d')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

