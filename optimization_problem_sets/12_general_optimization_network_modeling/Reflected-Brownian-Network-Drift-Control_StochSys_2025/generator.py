import random
import numpy as np
import json
from pathlib import Path
from fractions import Fraction as F
BASE=Path(__file__).resolve().parent
def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)

import zipfile
def sample(seed,scale):
    i={'small':1,'medium':4,'large':8}[scale]+slot(seed,scale)
    name=f'I{i:03d}'
    with zipfile.ZipFile(BASE/'instance_generator/seed_inputs.zip') as z:
        return json.loads(z.read(name+'.json')), name, {'small':100,'medium':10000,'large':1000000}[scale]

def generate(seed, scale="large"):
    base,name,target=sample(seed,scale)
    p=base['parameters']
    b=p['derived']
    d=b['state_dimension']
    rng=np.random.default_rng(seed)
    stress=rng.uniform(.125,2,d).tolist()
    for key,label in [('action_cost_coefficients','action_coefficients'),('holding_cost_coefficients','holding_coefficients')]:
        p[key]=(np.array(p[key])*rng.uniform(.72,1.28,d)).tolist()
        b['running_cost'][label]=p[key]
    p['initial_state']=rng.uniform(0,2,d).tolist()
    return dict(id=name,seed=seed,d=d,stress_boundary_penalty=stress,parameters=p,lo=b['action_lower'],hi=b['action_upper'],action_domain='continuous_cartesian_product',objective='Discounted continuous-time reflected diffusion, equations (11)-(12). No finite tree or joint-action menu.',tier=scale),{}


PROBLEM = "P0530"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
