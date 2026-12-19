import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


ROSTER = dict(zip(
    [f"{tier}_{index:02d}" for tier, k in [('small',3),('medium',4),('large',3)] for index in range(1,k+1)],
    [51,63,79,5001,5401,6007,7001,500001,520003,560011]))


def generate(seed, scale="large"):
    case=f'{scale}_{slot(seed,scale)+1:02}'
    n=ROSTER[case]
    rng=np.random.default_rng(seed)
    cap=6
    initial=rng.integers(1,6,n,dtype=np.int16)
    room=rng.integers(2,14,n,dtype=np.int16)
    fleet=int(n*rng.uniform(.24,.4))
    total=cap*fleet
    weights=rng.integers(1,9,(n,3),dtype=np.int16)
    cols=dict(distance_numerator=np.cumsum(rng.integers(2,17,n))+3*n,inventory_capacity=initial+room,initial_stock=initial,demand=np.column_stack([rng.integers(x,x+3,n,dtype=np.int16) for x in (0,3,6)]),demand_weight=weights)
    return dict(id=case,n=n,seed=seed,columns='data.npz',fleet=fleet,truck_capacity=cap,fixed_cost=4,twice_cost_per_distance=1,external_price=1,holding_supplier=1,holding_customer=1,loss_penalty=12+seed%4,initial_supplier=total+3,supplier_capacity=total+cap,supply=[total//2,total+3,total+cap+3],supply_quarters=[1,2,1],station_law='Independent across stations and days. Normalize each row of demand_weight.',distances='distance_numerator/n'),cols


PROBLEM = "P0501"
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
