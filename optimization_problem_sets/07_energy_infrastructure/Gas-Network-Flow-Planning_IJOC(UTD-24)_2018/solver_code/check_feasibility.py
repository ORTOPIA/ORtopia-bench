"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0213'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ebdc6762cf15f901b4e639abedc15daaf2a88bbf1eb74a291fbc69418e2c64de', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '4ebe9fa94704f8ab8a31244251bfbb8e6f83da9b1366edbd5e7643b3ebda9140', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '20af8f7faa3a737767ba4839ada32b6f0398c85475ae3c910b9add4b218dbe08', 'fe7cf626f0815a965349adb3073387e60c602c218ac8849d135405a3b620d7b2'),
    'real': ('P0213-REAL45-R3', 'data_instances/real/P0213-REAL45-R3/instance.json', '54f989d92e4143a7884505ce575d2da6abefb6e668b9b1a3b039c70b1b2fbf2f', None),
}
REGISTERED = ('20af8f7faa3a737767ba4839ada32b6f0398c85475ae3c910b9add4b218dbe08', 'fe7cf626f0815a965349adb3073387e60c602c218ac8849d135405a3b620d7b2')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

