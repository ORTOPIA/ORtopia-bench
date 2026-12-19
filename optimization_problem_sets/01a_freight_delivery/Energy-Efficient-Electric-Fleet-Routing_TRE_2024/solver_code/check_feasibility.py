"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0160'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '823896dd82f66f4676fe63be2a8881f2d8d074ef86f6c6c906b8d069cb6102ad', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '83260bdf2bdc1a523bded6a1fb21062e375770027051486bc174984b2f379a9b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '84be937232b2760a6c686da320f40bd73ee6fbd64a0f8383295d4236ff93c093', 'b56d6699b02beca224249676f19d80bc0c28feb23321938396c9bb171c50d3f4'),
    'real': ('P0160-Rio-cargo-bike-full-shift', 'data_instances/real/P0160-Rio-cargo-bike-full-shift/instance.json', '172af4f733009518f63925307dc8dc5e450add08308827c19ccbfb6c883964bc', None),
}
REGISTERED = ('84be937232b2760a6c686da320f40bd73ee6fbd64a0f8383295d4236ff93c093', 'b56d6699b02beca224249676f19d80bc0c28feb23321938396c9bb171c50d3f4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

