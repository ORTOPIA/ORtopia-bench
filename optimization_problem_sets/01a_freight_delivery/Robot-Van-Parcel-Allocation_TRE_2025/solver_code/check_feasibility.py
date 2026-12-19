"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0347'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f08f697f37aef0d946dc005ec5792d9c311adb7010382f8be79e14733ecfae31', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'ed584e603827cef42d3e042a89756845028a1ae975f68533a794c4be731103c3', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6a2da863e7e5c9df664753bc48701cb998eba1039761d8c7df1e8c75dd2cae15', '8b9fccf95dcbca340274cc4c3204a7c835a941b1210ab16f3b47b49e5afccc08'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'c8dee1cd9b5f165aac23499d94b89325730fca8d84f2e40fa5607372eb5df3a5', None),
}
REGISTERED = ('6a2da863e7e5c9df664753bc48701cb998eba1039761d8c7df1e8c75dd2cae15', '8b9fccf95dcbca340274cc4c3204a7c835a941b1210ab16f3b47b49e5afccc08')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

