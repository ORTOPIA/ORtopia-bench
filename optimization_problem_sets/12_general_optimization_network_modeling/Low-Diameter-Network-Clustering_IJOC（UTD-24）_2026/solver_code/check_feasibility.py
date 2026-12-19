"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0198'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '5fa87e61cc3cc6a95181c02d18b27f45b6731c5fbf56572bc13172c74cb89277', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'bcd7ef2261c2ded4f586b3b3b1b637a584a8324863ad1042460c0fcd12f5ecc9', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5c747bee14b42820d9cb6756ee4d93c48c0fb76706d795301d5bae34d944d57c', 'e608106f730b63ed327d1e974a550ab9aaf273260d067dfb5c982a9b873d7d61'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'c53d29f2471ce512a32e4d96b944f08b21762984a5b55fba4cc636dd420b965e', None),
}
REGISTERED = ('5c747bee14b42820d9cb6756ee4d93c48c0fb76706d795301d5bae34d944d57c', 'e608106f730b63ed327d1e974a550ab9aaf273260d067dfb5c982a9b873d7d61')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

