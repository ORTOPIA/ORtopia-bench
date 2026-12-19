"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0063'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '86e6c6a76adc3bf835fe33a970ae1828b5235cfb70d4296df64345592bb140d7', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '493a5241288a8c648ad1f50dafa608388f99877c890ab298ad4eb409cbb584a0', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'fe88b55a1bf58183d41911336672a883559b059fdc84632fc1b988700e94a24b', 'e8c3e443f15ab5804176532f10609eb40aca4c86aec25f53957b287276a14b1c'),
    'real': ('I012', 'data_instances/real/I012/instance.json', '6359303ca04b67fb0c833126975e852179e2d192b48b27dfc94751c8fab6468e', None),
}
REGISTERED = ('fe88b55a1bf58183d41911336672a883559b059fdc84632fc1b988700e94a24b', 'e8c3e443f15ab5804176532f10609eb40aca4c86aec25f53957b287276a14b1c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

