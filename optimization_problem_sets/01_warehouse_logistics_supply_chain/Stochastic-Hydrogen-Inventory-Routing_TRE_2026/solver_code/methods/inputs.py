from pathlib import Path

import hashlib

import json

import numpy as np


ROSTER = dict(zip(
    [f"{tier}_{index:02d}" for tier, k in [('small',3),('medium',4),('large',3)] for index in range(1,k+1)],
    [51,63,79,5001,5401,6007,7001,500001,520003,560011]))

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False)+"\n", encoding='utf8')

def generate(case, folder):
    n = ROSTER[case]
    seed = 24061603 + list(ROSTER).index(case)
    rng = np.random.Generator(np.random.PCG64(seed))
    vehicle_capacity = 6
    rank = np.arange(n,dtype=np.int32)
    distances_num = (4 + seed % 3)*n + (9 + seed % 5)*rank
    low = rng.integers(1,3,n,dtype=np.uint8)
    high = rng.integers(5,7,n,dtype=np.uint8)
    p_low = rng.choice(np.array([3,5],dtype=np.uint8),n)
    initial = rng.integers(1,4,n,dtype=np.uint8)
    # For an initial full-load delivery, station room equals the truck capacity.
    station_capacity = initial + vehicle_capacity
    witness_vehicles = (rank % 3 == 0)
    fleet = int(witness_vehicles.sum())
    total = int(vehicle_capacity*fleet)
    scarce_slots = (7*fleet)//10
    u0 = total + vehicle_capacity
    folder.mkdir(parents=True, exist_ok=True)
    columns = folder/(case+'.npz')
    np.savez_compressed(columns,distance_numerator=distances_num,inventory_capacity=station_capacity,
                        initial_stock=initial,low_demand=low,high_demand=high,p_low_eighths=p_low)
    inst = dict(id=case, n=n, seed=seed, columns=columns.name, column_sha256=hashlib.sha256(columns.read_bytes()).hexdigest(),
                fleet=fleet, truck_capacity=vehicle_capacity, fixed_cost=4, twice_cost_per_distance=1,
                external_price=1, holding_supplier=1, holding_customer=1, loss_penalty=12+seed%4,
                initial_supplier=total+3, supplier_capacity=u0, supply=[scarce_slots*vehicle_capacity+3,total+3,u0+3],
                supply_quarters=[1,2,1], station_law='independent across stations, suppliers and days',
                distances='station distance_numerator divided by n', site_index='0 to n-1; distance order',
                feasible_initial_witness='One full truck to each station of index 0 modulo 3; sell remaining supplier stock')
    return inst
