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
    label=f'{scale}_{slot(seed,scale)+1:02}'
    p['brownian_drift']+=rng.uniform(-.03,.03)
    p['brownian_variance_rate']*=rng.uniform(.8,1.2)
    p['derived']['brownian_law'].update(drift=p['brownian_drift'],variance_rate=p['brownian_variance_rate'])
    return dict(id=label,parameters=p,review='continuous',adjustment='adapted cumulative nondecreasing controls, no artificial cap'),{}


PROBLEM = "P0531"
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
