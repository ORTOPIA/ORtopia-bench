"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0099'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '5000f49f4f48d2fa416e7e71926d646e9eb037381da347cd7da1646606f4473d', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'd68076d7d12679c8232b9018bf9c6e010dcd49f762623178bc5fcfb39d73d8e8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c98bf80f1188ff1bc310a4a970a8969a95b590f40dc4ca17ad7e23a32273e93a', 'e231cfaaca5ca8bebef66a141d399801d0ef138c6fb3e1737e0687d768be79db'),
    'real': ('I016', 'data_instances/real/I016/instance.json', 'c097ca4aa9c79f319e499d6e4606a049a264fab0376eb42ee2e37dc0a83fe727', None),
}
REGISTERED = ('c98bf80f1188ff1bc310a4a970a8969a95b590f40dc4ca17ad7e23a32273e93a', 'e231cfaaca5ca8bebef66a141d399801d0ef138c6fb3e1737e0687d768be79db')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

