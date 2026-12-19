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
    rng=np.random.default_rng(seed)
    V=float(p['tank_capacity'])
    q=float(p['initial_state']['arrival_fuel'])
    price=float(F(str(p['initial_state']['price'])))
    k={'small':5,'medium':50,'large':400}[scale]+slot(seed,scale)
    legs=[]
    for t in range(k):
        # A joint distribution on physical fuel and next quote. The
        # conditional means vary by leg without a repeated template cycle.
        m=int(rng.integers(3,7))
        z=np.sort(rng.uniform(.12,.87,m))
        w=rng.dirichlet(np.ones(m)*2)
        c=price*np.exp(.27*(z-.5)+rng.normal(0,.18,m))
        legs.append(dict(consumption=(V*z).tolist(),probability=w.tolist(),next_price=c.tolist()))
    return dict(id=name,tank_capacity=V,initial_fuel=q,initial_price=price,legs=legs,domain='continuous',purchase='Closed interval [max(0,max(consumption)-remaining),tank_capacity-remaining]. Sample a common atom for consumption and next price after purchase.'),{}


PROBLEM = "P0525"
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
