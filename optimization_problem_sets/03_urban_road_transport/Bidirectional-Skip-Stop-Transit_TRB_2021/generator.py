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
import math
import random
from fractions import Fraction
from itertools import product


PHYSICAL_KEYS = ('L', 'K', 'H_min', 'tau', 'walking_speed', 'cruise_speed',
                 'transfer_penalty', 'vehicle_distance_cost', 'vehicle_time_cost',
                 'line_infrastructure_cost', 'stop_infrastructure_cost', 'value_of_time')

def generate(seed, scale="large"):
    raw,name,_=sample(seed,scale)
    source=raw['parameters']
    p={k:source[k] for k in PHYSICAL_KEYS}
    r=np.random.default_rng(seed)
    od=dict(source['lambda'])
    for k in ('origin_cos','destination_cos','offset_cos','offset_sin'):
        od[k]*=r.uniform(.72,1.28)
    od['origin_phase'],od['destination_phase']=r.random(2).tolist()
    od['rate']*=r.uniform(.95,1.04)
    p['lambda']=od
    p['walking_speed']*=r.uniform(.9,1.1)
    p['tau']*=r.uniform(.93,1.07)
    p['vehicle_time_cost']*=r.uniform(.9,1.1)
    return dict(id=name,seed=seed,parameters=p,line_count_values=[1,2,3,4],
        demand_encoding='Angles x,y in turns around the ring times 2*pi. With phases a,b in turns, rate*(1+origin_cos*cos(x-2*pi*a)+destination_cos*cos(y-2*pi*b))*(1+offset_cos*cos(y-x)+offset_sin*sin(y-x)).',
        periodic_extension='Extend OD density periodically in each coordinate, including repeated wraps.',
        convention='Equation (5) uses labelled bounds and the same triangle in both directions. Equation (8) uses m_cw for both baseline terms as printed.',
        domain='Equation (14), independent continuous headways and shared spacing functions s(x)>0, T(x)>=1. No anchor interpolation, spacing catalogue or finite headway menu.'),{}


PROBLEM = "P0529"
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
