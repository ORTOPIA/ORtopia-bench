"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0460'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'd981ef8883790524675c2abe52e4208fe35bea2990a24997df4097826fc4be80', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'e2630a35c8e4b4138dd7050a5f286312e55c2f9ca8dc3fc98eadf8e62392b0f3', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '695b968076bfc206e8e2f03392eac4f366b6b2277426dfcc056b3ba5f76fe68d', 'b812d33338394ea825546318b8a17972019e58c2ce183620e55039fd6e5e4fb9'),
    'real': ('P0460-OHIO-CW-2013-PALLETS', 'data_instances/real/P0460-OHIO-CW-2013-PALLETS/instance.json', '3bb21a65f571e9cd8ca2be33e040594ab6bef61f5b79d19942eb71966bc3f0aa', None),
}
REGISTERED = ('695b968076bfc206e8e2f03392eac4f366b6b2277426dfcc056b3ba5f76fe68d', 'b812d33338394ea825546318b8a17972019e58c2ce183620e55039fd6e5e4fb9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

