"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0183'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f727b7a88b1d423880f4881ac5476497015e18feaecb9f841d16b1df90e2c688', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '0587147dedcf36dc5f5305d19d155a8653d519de21fbdbcbddd10f237caf6d72', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '8f400a26cd8eba423848a14ef66889c9fd91939074ae49471c9e4ddb3c6c77b5', '0657eac532f99c0c588a5c90901f2a2dd3da18073e2b48af11077fbbb56b649a'),
    'real': ('P0183-Renault-Cyclic-Inbound', 'data_instances/real/P0183-Renault-Cyclic-Inbound/instance.json', '94e180be9b9644532e1aabdd3d48b8aee0456749f2f6884ebf9040d4782485c5', None),
}
REGISTERED = ('8f400a26cd8eba423848a14ef66889c9fd91939074ae49471c9e4ddb3c6c77b5', '0657eac532f99c0c588a5c90901f2a2dd3da18073e2b48af11077fbbb56b649a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

