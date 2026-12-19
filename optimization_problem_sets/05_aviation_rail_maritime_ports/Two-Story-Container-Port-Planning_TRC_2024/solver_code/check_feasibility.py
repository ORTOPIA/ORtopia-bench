"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0202'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '318959e96d13dcda4366e2604dd9ae6903705810ce24a5ce1a6b31a29e97bb82', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b47cdae00595a7c89d497df29a63164ced98890c26ed055286462980ea6aa976', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0d998cf37f0e90d57c016a2aaf9462ab3410cb23618cbd0f58f03ede8d9fa0c3', '456c2cc7f3165457c32c2dca7dde34d1162baa4119f29d039a35e8a89cf06049'),
    'real': ('P0202-REAL45-R3', 'data_instances/real/P0202-REAL45-R3/instance.json', '96bcf72eb5386416ccd6930fb517ff53928b7b994a06416a78b041f7ad45ca90', None),
}
REGISTERED = ('0d998cf37f0e90d57c016a2aaf9462ab3410cb23618cbd0f58f03ede8d9fa0c3', '456c2cc7f3165457c32c2dca7dde34d1162baa4119f29d039a35e8a89cf06049')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

