"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0082'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'bd055fcaff9fda7fb6d12d4612253a76c28b8cbedb5ce77a50eeea579a2ad24f', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'eb918bdaf8ff5a87af7a9a96793b1edf93e611669bbc4e0228631f6955654907', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'df9934747dc4cd6abe8dbf5d8241886160a3531194c56b2cbdbb0f8e8f9cd18f', '45c3088175c21856da059ca944bbbe50e5e23a1f8cbb35315a8c6a0e13d0eead'),
    'real': ('I015', 'data_instances/real/I015/instance.json', '6f7d56219da0e175b4daff674c637bbc5581137c76f8c044f1da95b160724b23', None),
}
REGISTERED = ('df9934747dc4cd6abe8dbf5d8241886160a3531194c56b2cbdbb0f8e8f9cd18f', '45c3088175c21856da059ca944bbbe50e5e23a1f8cbb35315a8c6a0e13d0eead')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

