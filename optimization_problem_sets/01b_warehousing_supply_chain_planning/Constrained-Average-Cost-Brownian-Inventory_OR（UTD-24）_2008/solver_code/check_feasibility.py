"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0523'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '01c6b3de787eca15cdf46c3b027cf2a0f4cfa7b4bc8cd9710f894445433d70a9', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b31e31be26a87496c639ec1fe08c278a5479058c9ef5fd5c2f9321a3d73c1c71', None),
    'large': ('I001', 'data_instances/large/I001/instance.json', 'ce56fc3d0f5e552c268e0ed2df631898801433d599a46820f2b46fa2c42485ca', None),
    'real': ('P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2', 'data_instances/real/P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2/instance.json', 'b64c689c1a7ca066b4fd4f6b5c553f1537dfb7bd46f777b116709c001e661fe1', None),
}
REGISTERED = ('ce56fc3d0f5e552c268e0ed2df631898801433d599a46820f2b46fa2c42485ca', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

