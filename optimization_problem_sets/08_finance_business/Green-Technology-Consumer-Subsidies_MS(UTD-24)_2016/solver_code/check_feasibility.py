"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0473'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'cb35aa7cc33a68b2a3dfdf37fc6018716aa7cebfc8635a888a9173f1fa970de2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e923afeb1fb797fbca91da3c4ca6b154e692b13bdc890e7af1cf36fa370ddf6a', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0c6abe00d4538759acfaabc2d7652356d06945993c3c4e4a933ea8b4e2ac9d40', 'bca738074ae640c33252291614ab08d01f8f5f79a37b217a34075949cb999607'),
    'real': ('P0473-R2-MASS-LINK', 'data_instances/real/P0473-R2-MASS-LINK/instance.json', '4fdfcc068c840768d39dd735e42eb26ea7e8762d6d5d180b627718d568e10619', None),
}
REGISTERED = ('0c6abe00d4538759acfaabc2d7652356d06945993c3c4e4a933ea8b4e2ac9d40', 'bca738074ae640c33252291614ab08d01f8f5f79a37b217a34075949cb999607')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

