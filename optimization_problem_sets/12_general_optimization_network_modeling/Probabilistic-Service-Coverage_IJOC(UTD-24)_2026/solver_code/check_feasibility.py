"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0432'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '5a40a54f8e49b2dcf60b1da0c75428ad197b180368daba4b86ad2db3136a9f34', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '8f49869c442722e1ba9f116aafdf95e329fb0da2e6689aec9df215bce56b0f78', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7beaffc3fffb1e5de7a596f07156c6019558c89f9ee64db863147d3a84a3a4c5', 'a62166e4811017b93b03805820fba2a802fe25e586a638918aa049c36f9e2035'),
    'real': ('I012', 'data_instances/real/I012/instance.json', '2b208b4ba34eb0777aff6c682924c4cad34db95a397325b00e8f535d9d30ec4a', None),
}
REGISTERED = ('7beaffc3fffb1e5de7a596f07156c6019558c89f9ee64db863147d3a84a3a4c5', 'a62166e4811017b93b03805820fba2a802fe25e586a638918aa049c36f9e2035')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

