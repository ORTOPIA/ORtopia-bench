"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0461'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0f6b7119f60d513c8240ec4d65a0243719d91fedc7facbc9f073dcffcbe6ba53', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '78ca1d3cc30efab7e1e24cb0dd8a9ae5566dde43196b20f5cbdb366bdd932289', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ff6756cf9f12a6c125db4ef2642d9fc5f9b6a9f44908c94789fdc69ea49a4f59', '959dfc57f620b5ab6ced22a1a53c62f45770cdc5855f7dcda44fd03aaa6ced3a'),
    'real': ('P0461-REAL45-R3', 'data_instances/real/P0461-REAL45-R3/instance.json', '6717d4ba7f5a9d8c92821fd4d0a1b360f89475e6067a7dab45d3276e613a9dac', None),
}
REGISTERED = ('ff6756cf9f12a6c125db4ef2642d9fc5f9b6a9f44908c94789fdc69ea49a4f59', '959dfc57f620b5ab6ced22a1a53c62f45770cdc5855f7dcda44fd03aaa6ced3a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

