"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0053'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f5ea18a7f75505655105e94a063fde8f21f4518d16cf1dc19d887b2639af16ad', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '23e26bee191c414de13a015ad0ef13985e3a7a711e8c9a6c7f91e31116750a9d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '62153f50857708d90a79d98c283e0c5eb14856d737975cf64ff528039b65be7b', 'ea1bcf65a8ff8f6edae8bb3e2e1dee427535a13268e555751868ecd9115998ca'),
    'real': ('I011', 'data_instances/real/I011/instance.json', '994f17cde44382dc35207d03f4f2f435d24c2fcfbe8d04f4bbd7240cb7a97ba2', None),
}
REGISTERED = ('62153f50857708d90a79d98c283e0c5eb14856d737975cf64ff528039b65be7b', 'ea1bcf65a8ff8f6edae8bb3e2e1dee427535a13268e555751868ecd9115998ca')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

