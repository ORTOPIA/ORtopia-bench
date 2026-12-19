"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0045'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '99d4b8799a7ee9c6757557b057638c413ade95aa93daf556f35e1042d278a1d4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '82062ca679006ff9480d5949a007efd8df33f23c344ec989dc87c9ebca6f25ff', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f9790e0b5e8a15a3270449d6229b1a081e67a31f6988fcc746f487ec3f673456', '5962626b0f81ec156b9c25d453f633e516117b1ea8bbfef93bb39b1c0c565359'),
    'real': ('P0045-REAL45-R3', 'data_instances/real/P0045-REAL45-R3/instance.json', '6584c62b3efb4a3a00d80c977ff35b925058032c8ff1307685c6351cdf3b51b2', None),
}
REGISTERED = ('f9790e0b5e8a15a3270449d6229b1a081e67a31f6988fcc746f487ec3f673456', '5962626b0f81ec156b9c25d453f633e516117b1ea8bbfef93bb39b1c0c565359')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

