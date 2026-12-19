"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0214'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', 'f49d3e1c5347285eb4944521a432dcb30e36823132ace6a58c8946f1af397b6b', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '9fa423d139615c8e80494e58665cbb04bb7239d596e287c9924c5e0af8fffffe', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'cdce4c994dd3eeb2a80fa41b058b41c2a220d9cd0894243d8d687065b2e8f480', 'e460615862330b555677b1ab8589a3c683e42ca1a8b57412ec1a64bc7733bb01'),
    'real': ('P0214-EDP-WIND-FARM1-2017', 'data_instances/real/P0214-EDP-WIND-FARM1-2017/instance.json', '821b2da13612d35e6f65b1022252e94144f8efc94ba2abde8de38fe43b1a8e12', None),
}
REGISTERED = ('cdce4c994dd3eeb2a80fa41b058b41c2a220d9cd0894243d8d687065b2e8f480', 'e460615862330b555677b1ab8589a3c683e42ca1a8b57412ec1a64bc7733bb01')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

