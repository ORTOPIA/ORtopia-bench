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
    law=p['evaluation']['true_demand_cdf']
    w=np.asarray(law['probabilities'],float)
    means=np.asarray(law['atoms'],float)
    q=rng.choice(means,size=target+max(25,target//10),p=w/w.sum())
    history=np.maximum(0,q*rng.lognormal(-.02,.2,len(q))+rng.exponential(.1,len(q)))
    return dict(id=label,sample_count=len(history),underage=p['underage_cost'],overage=p['overage_cost'],information='Only observed historical demand'),dict(history=history)

def generate_oracle(secret_rng,d,a):
    j=int(d['id'].split('_')[1])-1
    scale=d['id'].split('_')[0]
    law=sample(j,scale)[0]['parameters']['evaluation']['true_demand_cdf']
    w=np.asarray(law['probabilities'],float)
    means=np.asarray(law['atoms'],float)
    n=65536
    q=secret_rng.choice(means,size=n,p=w/w.sum())
    return dict(holdout=np.maximum(0,q*secret_rng.lognormal(-.02,.2,n)+secret_rng.exponential(.1,n)))


PROBLEM = "P0535"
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
