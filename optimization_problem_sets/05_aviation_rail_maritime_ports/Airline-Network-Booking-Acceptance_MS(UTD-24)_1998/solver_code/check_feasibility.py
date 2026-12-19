"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0446'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '8bb90ca01a10c30f9207364580154fe458f5417c3d2fe64637f949979f807f56', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6654ead9eb12dfe3a3b822f6601fa17eb1c4df87a820831522848fdd980d2dbf', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '2d46b093fabb56b672b2c62c9ca3355992d041c87721af5bd3b0a7e13b49b6a5', '89cedd34d7f1fd92790d53503e3268379079413c3becbcc3a19c28db46a8f7df'),
    'real': ('bts_bet_anc_sea_20261208', 'data_instances/real/bts_bet_anc_sea_20261208/instance.json', '1edd143f4703fcc323f4e39b965a3ed867c39711c8dce8ccedba2e64ce523bb6', None),
}
REGISTERED = ('2d46b093fabb56b672b2c62c9ca3355992d041c87721af5bd3b0a7e13b49b6a5', '89cedd34d7f1fd92790d53503e3268379079413c3becbcc3a19c28db46a8f7df')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

