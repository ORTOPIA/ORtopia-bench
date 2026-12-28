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
import hashlib
import math
from fractions import Fraction

import numpy as np


TIERS = {'small': (100, 20, 30), 'medium': (10000, 40, 60),
         'large': (1000000, 60, 90)}
OPERATING = {
    'L': 'region_length', 'W': 'region_width', 'K': 'bus_capacity',
    'vw': 'walking_speed', 'vi': 'bus_cruise_speed', 'ht': 'trunk_headway',
    'lo': 'minimum_feeder_headway', 'hi': 'maximum_feeder_headway',
    't0': 'fixed_stop_time', 'ta': 'alighting_time', 'tb': 'boarding_time',
    'tp': 'feeder_to_trunk_transfer_delay', 'td': 'trunk_to_feeder_transfer_delay',
    'theta': 'value_of_time', 'ps': 'stop_cost_rate',
}
DEMAND = ('collection_demand', 'distribution_demand')
RATE_KEYS = ('a_m', 'b_m', 'c_m', 'a_v', 'b_v')

def generate(seed, scale="large"):
    base,name,_=sample(seed,scale)
    src=base["parameters"];rng=np.random.default_rng(seed)
    p={field:src[field] for field in OPERATING.values()}
    p["capacity_rate_coefficients"]={k:src["capacity_rate_coefficients"][k] for k in RATE_KEYS}
    # Vary independent physical and spatial data rather than an auxiliary lattice size.
    p["stop_cost_rate"]=float(rng.uniform(.03,.7))
    p["walking_speed"]*=float(rng.uniform(.85,1.25))
    for key in DEMAND:
        net=np.asarray(src[key])
        p[key]=(net*rng.uniform(.76,1.24,net.shape)).tolist()
    hp,hd,hx=p['minimum_feeder_headway'],max(p['trunk_headway'],p['minimum_feeder_headway']),p['maximum_feeder_headway']
    # Tensor Bernstein hull bounds are uniform over X. This initial feasible
    # witness does not restrict either spacing function.
    line=[p['region_width']*np.max(np.mean(p[key],axis=1)) for key in DEMAND]
    s=.9*p['bus_capacity']/max(hp*line[0],hd*line[1])
    return dict(id=name,seed=seed,parameters=p,headway_intervals=[[hp,hx],[hd,hx]],
        decision_functions=['S_I(x)','H_Ip(x)','H_Id(x)','B(x,y)'],
        demand_encoding="Tensor Bernstein basis on x/L,y/W. Each matrix entry is a control coefficient.",
        domain="All positive integrable spacings and headways satisfying (15c)-(15f), with no action catalogues.",
        witness=dict(S=s,Hp=hp,Hd=hd,B=.4)),{}


PROBLEM = "P0528"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    if "--registered" in sys.argv:
        sys.argv.remove("--registered")
        # Registered sources are different from the random generator's draws.
        sys.path.insert(0, str(BASE/"solver_code"))
        from runtime import main
        main("generate")
        raise SystemExit(0)

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
