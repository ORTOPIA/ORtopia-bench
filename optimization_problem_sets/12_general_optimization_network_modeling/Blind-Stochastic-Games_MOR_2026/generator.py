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

def rat(z):return F(z['numerator'],z['denominator'])
def generate(seed, scale="large"):
    base,name,target=sample(seed,scale)
    p=base['parameters']
    game=p['game']
    b=list(map(rat,p['initial_belief']))
    n=len(b)
    rng=random.Random(seed)
    transition=[]
    for i in range(3):
        for j in range(2):
            kernel=[]
            for s in range(n):
                row=[rat(z) for z in game['p'][s][i][j]]
                w=[rng.randint(1,40) for _ in row]
                kernel.append([str((5*r+2*int(s==t)+F(w[t],sum(w)))/8) for t,r in enumerate(row)])
            transition.append(kernel)
    H=T=1
    while 2*H<target:H=6*H+1;T+=1
    return dict(id=name,seed=seed,initial=list(map(str,b)),transition=transition,action_index='2*i+j; row=old state, column=new state',rewards=[[[str(rat(z)) for z in pair] for pair in r] for r in game['g']],objective='Uniform value. T is a finite test horizon only.',T=T),{}


PROBLEM = "P0538"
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
