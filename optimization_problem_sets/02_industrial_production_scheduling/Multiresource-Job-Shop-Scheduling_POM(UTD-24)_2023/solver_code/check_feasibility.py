"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0075'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0f3a858a3467a2afecaa8713de905d5423678aa2d11c443cebcc7963435f77a5', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'b60330ba3c37cff1354c73bdab1101c752644c7f9a25f2d4165b46e28fe37490', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5519b368b11e693567cddc5ad0aa203390db7fc552fd180c8046fc97d59057f4', 'ffe748b285d7ba5ade2551dd58160fde33b34a1c857d4013bcedeb0ca4b6b7a1'),
    'real': ('I016', 'data_instances/real/I016/instance.json', '8825546c4f3ddc793ca0807eaaa3b9f826d3d49c883a9661fc3bc182390e3704', None),
}
REGISTERED = ('5519b368b11e693567cddc5ad0aa203390db7fc552fd180c8046fc97d59057f4', 'ffe748b285d7ba5ade2551dd58160fde33b34a1c857d4013bcedeb0ca4b6b7a1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

