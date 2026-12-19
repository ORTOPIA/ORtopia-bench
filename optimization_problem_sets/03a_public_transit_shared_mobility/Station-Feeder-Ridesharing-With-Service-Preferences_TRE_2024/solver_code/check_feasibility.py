"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0081'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4937a1acf52b2e6e6094ff1fc09cee4f970179e1315e3df3727371dd85d36903', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'a1004dff56b3d4ecc43705b7b518ae8d75991f16bb78365aec3bfbba6ff140ca', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd3feb5985adbbeb9f2764b573773461d6d1540bc50c22737053d77cf52c25277', 'd0a8fac00c767200fa1b9a203853ecc76b4b016379a0ad1297e956e1d394933d'),
    'real': ('penn_station_tlc_feeder', 'data_instances/real/penn_station_tlc_feeder/instance.json', '7902742fa4118da284135e1a1dcfdf493c5cccdd03f760759f2ca69902c5290c', None),
}
REGISTERED = ('d3feb5985adbbeb9f2764b573773461d6d1540bc50c22737053d77cf52c25277', 'd0a8fac00c767200fa1b9a203853ecc76b4b016379a0ad1297e956e1d394933d')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

