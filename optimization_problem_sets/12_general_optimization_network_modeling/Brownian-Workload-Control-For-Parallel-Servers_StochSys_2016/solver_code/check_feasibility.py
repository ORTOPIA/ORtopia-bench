"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0506'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0271403cc66f14bfbda809ba28071e66bbe72451b1944d0c0e363164352d97b9', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', '45eaa4dd31a65456f52f58f7b8a5f366e954fc4efd0276f263e2368bb4463b98', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f99d3ab3f6786d42fe1e4c1ad33bf06dfc59f821719d867111af668f48a83bdb', 'ee856cdfa6574300e4fc194f2fe5c1370a392b0a43ceca0a17c388cc990a2b62'),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'da824f7d2edfa11a4543efb60ccce280e138bc8facb77165fe57b9175445051b', None),
}
REGISTERED = ('f99d3ab3f6786d42fe1e4c1ad33bf06dfc59f821719d867111af668f48a83bdb', 'ee856cdfa6574300e4fc194f2fe5c1370a392b0a43ceca0a17c388cc990a2b62')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

