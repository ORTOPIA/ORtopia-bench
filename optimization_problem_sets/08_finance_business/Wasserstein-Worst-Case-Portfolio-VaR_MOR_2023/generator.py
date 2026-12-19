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
from fractions import Fraction
from statistics import NormalDist
from math import sqrt,exp,pi
import numpy as np
D=1<<36
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];w=np.asarray(p["portfolio_weights"]);norm=p["ground_norm"]
    a=np.asarray(norm["matrix"])
    assert np.array_equal(a,np.diag(np.diag(a))) and np.all(np.diag(a)>0)
    mu=-float(w@np.array(p["nominal"]["mean"]))
    sd=sqrt(float(w@np.array(p["nominal"]["covariance"])@w))
    coords=[abs(Fraction(float(i))/Fraction(float(d))) for i,d in zip(w,np.diag(a))]
    if norm["order"]==1:dual=max(coords)
    elif norm["order"]=="infinity":dual=sum(coords)
    elif norm["order"]==2:dual=Fraction(sqrt(float(sum(i*i for i in coords))))
    else:raise ValueError("Unsupported ground norm")
    budget=dual*Fraction(float(p["wasserstein_radius"]))
    n=target+7+seed%31
    return dict(id=instance_id,seed=seed,target=target,variables=n+1,constraints=n+1,cells=n,loss_mean=mu,loss_sd=sd,
                tail=str(Fraction(p["tail_probability"])),budget=str(budget),loss_denominator=D)


def generate(seed, scale="large"):
    base,name,target=sample(seed,scale)
    p=base['parameters']
    rng=np.random.default_rng(seed)
    label=f'{scale}_{slot(seed,scale)+1:02}'
    p['wasserstein_radius']*=rng.uniform(.7,1.4)
    p.pop('derived',None)
    d=make_instance(base,label,seed,target)
    d['parameters']=p
    d['continuous_reference']='Original multivariate law and ground norm; cells only for numerical integration.'
    for key in ['cells','target','variables','constraints','loss_denominator']:d.pop(key,None)
    d['branch']='[nominal VaR,+infinity)'
    d['continuous_reference']='Equation (41), p=1, Gaussian projection with the original portfolio and ground norm.'
    return d,{}


PROBLEM = "P0533"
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
