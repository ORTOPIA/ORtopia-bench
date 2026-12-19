"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0462'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '00b68fff905bf7db20fb80bc17436f605527d7592fce3b2a54f04c64338e8f45', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'b86069db6378a1ed23553bf69ceaf0f08cff18f6e4d58158d9b10a363558fcb4', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '55fec38aea3ffea84cbac7d6198c3755ac77d113cf272589f8a724851b21f2d7', '487e41a1a1f91d71d53d7b2d1243c2ad454994205de4b83dca23a5c9b7a808cb'),
    'real': ('ortec_grocery_20261208', 'data_instances/real/ortec_grocery_20261208/instance.json', 'eaf2a406550ef1327b46604e6bebac9fc3a790c3c5c2c49fbcaaf69fd0d2dbf6', None),
}
REGISTERED = ('55fec38aea3ffea84cbac7d6198c3755ac77d113cf272589f8a724851b21f2d7', '487e41a1a1f91d71d53d7b2d1243c2ad454994205de4b83dca23a5c9b7a808cb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

