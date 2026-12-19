"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0498'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'c4b49f1a825b50bd8269e6ecd017d430bc5552c4498a5ebd4920437b3d88787e', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'b0bff8da4a37e1f88e516ad492d0cc646a4d04d063f1f526f11f486f071ac18e', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '20c6cb2b290d2d724ab4944d1087fdde66f31be20175e87e62971ffc2336dad2', 'bce86908a6d5660764d1dcd45f4e2ffd20a52c0a3459b3c022faf6aea13fa0bb'),
    'real': ('P0498-FOOD23-PRIVATE-MLE-PRICING-v2', 'data_instances/real/P0498-FOOD23-PRIVATE-MLE-PRICING-v2/instance.json', '6d2a9c41b35bfa9dd13f8bf19a3b367c0ab17fbe90fd5175425516f4fc3d0330', None),
}
REGISTERED = ('076fb74eff821b42af1440907f63e881d6059ec4ca75a6841ca703b9d8ab1c8a', 'bce86908a6d5660764d1dcd45f4e2ffd20a52c0a3459b3c022faf6aea13fa0bb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

