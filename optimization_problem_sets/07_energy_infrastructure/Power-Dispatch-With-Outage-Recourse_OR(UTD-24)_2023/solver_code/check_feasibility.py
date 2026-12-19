"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0210'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4a03f67525829f9e6be456dbed9db17d57a032681eeb4b44f322880757a71774', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e1378eaee5142695f798c06dfd2994adfd06d58a2e64379c32888f1c93c87033', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '3e486fa79e3eac57870f0e28a93ab361e37ea9572e26b71fe33675614c83cc14', '29d6d443059669de1b5e037a5abc43b89965828ca85cee295515517f74ca4b54'),
    'real': ('P0210-R2-TX-SECURITY', 'data_instances/real/P0210-R2-TX-SECURITY/instance.json', 'c2fa43e324966db5f12df09dc6c869420ef4582bd167290dccf418f3895ff60e', None),
}
REGISTERED = ('3e486fa79e3eac57870f0e28a93ab361e37ea9572e26b71fe33675614c83cc14', '29d6d443059669de1b5e037a5abc43b89965828ca85cee295515517f74ca4b54')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

