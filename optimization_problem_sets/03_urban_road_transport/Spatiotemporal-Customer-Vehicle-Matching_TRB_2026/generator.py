import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


CASES={"small":([6,7,8],10,100),"medium":([74,80,86,94],48,10000),"large":([1180,1230,1280],240,1000000)}


RADII=[.125,.375,.75,1.]


TAUS=[2.,4.]


def base(tier,k,seed):
    zs,H,threshold=CASES[tier];z=zs[k]; rng=np.random.default_rng(seed)
    choices=rng.choice(390*4*6,size=z,replace=False)
    return {"id":f"{tier}_{k+1:02}","target":threshold,"epochs":H,"step":.5,
            "horizon":H*.5,"dimension":1,"norm":2,"constant_shared_tau_menu":TAUS,"radius_menu":RADII,
            "zones":[{"volume_eighths":10+int(i)//24,"initial_demand_count":3+(int(i)//6)%4,
                "excess_supply_count":1+int(i)%6} for i in choices],
            "arrival_count_rate":"initial_demand_count/4 for both types","density_grid":"counts 1 through 24; linear interpolation"}


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=base(scale,j,seed)
    d.pop('constant_shared_tau_menu')
    d.update(tau_menu=[.5,1,1.5,2,2.5,3,4,5],tau_scope='Choose at every matching epoch, common across zones',radius_menu=np.linspace(.05,1.,13+j).tolist(),arrival_count_rate='Per-zone demand and supply rate vectors on four equal subintervals')
    for z in d['zones']:
        x=rng.uniform(.5,1.5,4)*z['initial_demand_count']/4
        z.update(demand_rate=x.tolist(),supply_rate=(x*rng.uniform(1.02,1.4,4)).tolist())
    d.pop('density_grid')
    d['diagnostic_tau']=d.pop('tau_menu')
    d['diagnostic_radii']=d.pop('radius_menu')
    d['continuous_domain']='Positive common interval chosen over time and any admissible radius by zone. Menus only for diagnostics.'
    return d,{}


PROBLEM = "P0500"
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
