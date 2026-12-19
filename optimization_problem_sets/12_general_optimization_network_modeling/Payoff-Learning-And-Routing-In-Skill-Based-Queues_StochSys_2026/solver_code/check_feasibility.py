"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0468'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '30f41282e39fad4c25de693c1f05dc121d4e5bc145b7d96b3fa097b754417613', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'c79c3292e2436ef26b193e4438e5f955d009540189e9f029847dab41f9737c14', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', '5f74e8d6de7dd8469a87be63190ee6f0b5e4e7e8c9150e51890c05b8fde81862', 'f990a5cdd3586b3f22a772ec4a9a4b2781273425983af3ed1eb499d34117ed5a'),
    'real': ('P0468-USBANK-FIRST-CONTACT-20020701', 'data_instances/real/P0468-USBANK-FIRST-CONTACT-20020701/instance.json', 'ec3c58b6f93921868edfa5c96e0b32c9246c8e1536130a58fddbddd8a41b866a', None),
}
REGISTERED = ('5a45fc09f18fba5ef895fbee5b93c7477967b405bba12a6e98e860223a5923a7', 'd2543705322b52cb511abdeb5c5355e532c5294467671ba2333df40f6cf815b8')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

