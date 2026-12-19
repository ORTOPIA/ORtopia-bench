import random
import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


TIERS={"small":(10,[22,26,30],100),"medium":(72,[115,125,138,150],10000),
       "large":(640,[1350,1450,1550],1000000)}


def base(tier,j):
    G,hs,target=TIERS[tier]
    return {"id":f"{tier}_{j+1:02}","grid_radius":G,"horizon":hs[j],"threshold":target,
            "route_metres":2560,"cruise_metres_per_step":64,"epoch_steps":24,"target_buses":1,
            "scheduled_reference_buses":1,"standby_count":1,"arrivals_per_metre_step":(4+j)/131072,
            "boarding_steps":1.,"alighting_steps":.5,"passenger_cost":1/16,"agency_cost":(3+j)/32,
            "large_shock_metres":80+16*j,"small_shock_metres":20+4*j,
            "initial_target_deviation_grid":max(1,G//4),"max_abs_deviation_metres":960,
            "shock_probabilities_eighths":[1,2,2,2,1],"epoch_cost_rounding":"nearest millionth; ties even"}


def generate(seed, scale="large"):
    j=slot(seed,scale)
    d=base(scale,j)
    rng=random.Random(seed)
    n,m={'small':(3,2),'medium':(5,3),'large':(9,5)}[scale]

    L=d['route_metres'];E=d['cruise_metres_per_step'];dt=d['epoch_steps']
    S=L/n
    speed=E*(1-d['arrivals_per_metre_step']*d['boarding_steps']*S)
    occupancy=d['arrivals_per_metre_step']*S/((2-2*speed/L)*2*speed/L)
    scheduled=np.arange(n-1,-1,-1)*S
    standby=np.array([rng.uniform(0,L) for _ in range(m)])
    dev=np.array([rng.uniform(-.32*S,.32*S) for _ in range(n)])
    O=np.array([rng.uniform(.7,1.7)*occupancy for _ in range(n)])
    dist=np.abs(standby[:,None]-(scheduled[None,:]+dt*speed)%L)
    dist=np.minimum(dist,L-dist)
    for key in ('grid_radius','initial_target_deviation_grid','max_abs_deviation_metres','epoch_cost_rounding','threshold'):
        d.pop(key,None)
    d.update(target_buses=n,standby_count=m,scheduled_reference_buses=n,
        initial_deviation_metres=dev.tolist(),initial_occupancy=O.tolist(),
        initial_standby_position=standby.tolist(),initial_standby_return_steps=[0]*m,
        initial_deadheading_cost=(dist*d['agency_cost']/E).tolist(),
        diagnostic_epochs=d.pop('horizon'),scheduled_speed=speed,
        objective='Infinite-horizon substitution on continuous state. All feasible matchings under (21)-(29). Retirement duration per (14), recompute from occupancy at insertion.',
        shock_law='Independent additive shocks at each vehicle/step, support [-large,-small,0,small,large] in metres with probabilities in eighths. No clipping.')
    d['large_shock_metres']=rng.uniform(3,12)
    d['small_shock_metres']=rng.uniform(.5,2)
    return d,{}


PROBLEM = "P0502"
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
