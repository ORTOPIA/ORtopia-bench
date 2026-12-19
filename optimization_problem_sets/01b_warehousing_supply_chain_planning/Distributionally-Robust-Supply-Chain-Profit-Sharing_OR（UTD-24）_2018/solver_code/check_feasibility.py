"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0456'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4abc0b94747b47a33472440349a2d65b7b00b610646304649f3fb9086dc05796', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'a88cb915c0bc27c529cda75b6a270c07a9976c1baeea911fe9a5d62523d4ab93', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'fd627f56dc0d1b552054b884b95ec972bf7178b5e3dac92f0bf789ec72ed4de0', '5b4787d39079cbd26385ae1eb9bacde01177d5c975d1f52674798474d6a128d7'),
    'real': ('P0456-real-contract-network-v2', 'data_instances/real/P0456-real-contract-network-v2/instance.json', 'c0e4f384c217ff487dcf3b11e683b819ce692110accfaac5aeb8dceb8296228f', None),
}
REGISTERED = ('fd627f56dc0d1b552054b884b95ec972bf7178b5e3dac92f0bf789ec72ed4de0', '5b4787d39079cbd26385ae1eb9bacde01177d5c975d1f52674798474d6a128d7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

