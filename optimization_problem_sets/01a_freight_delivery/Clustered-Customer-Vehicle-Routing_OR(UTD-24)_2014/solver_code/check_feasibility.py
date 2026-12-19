"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0048'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '49c9ee1178da51efa74d4abc23b30564538cac9e1b8dfd44585cfb81f1cf33b8', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'a1d31532dcb00c0b10aa4bfb055693ab1a52c53883066e3ffa612db6e557c6df', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ee31e613de327b782a88768cc988453192205c95270f20179714d3d0749905c7', 'ea6852b20141fca3a615f36e5062e842a588831b0e761225617d093215130f85'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'af319951bfff8b3aed88e3c6aae3889221109c5172bd631d48aeab81a12155fb', None),
}
REGISTERED = ('ee31e613de327b782a88768cc988453192205c95270f20179714d3d0749905c7', 'ea6852b20141fca3a615f36e5062e842a588831b0e761225617d093215130f85')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

