"""Input-only generator. Seeded independently of the solver and output files."""
import random


def _sample(seed,scale):
    rng=random.Random(seed)
    size=dict(small=3,medium=6,large=64)[scale]
    # Use full two-row regions. An incomplete last row can leave a corner
    # with only one incoming phase, preventing a mandatory phase change.
    cols=dict(small=3,medium=3,large=8)[scale]
    coords=[[i%cols*22.,(2*(i//cols)+j)*22.] for i in range(size) for j in range(2)]
    edges=[]
    for i,(x,y) in enumerate(coords):
        for j,(xx,yy) in enumerate(coords):
            dx,dy=abs(x-xx),abs(y-yy)
            if dx+dy==22 or (dx==dy==22 and rng.random()<.38):
                length=(dx**2+dy**2)**.5
                lanes=rng.choice((1,1,2))
                edges.append({'from':i,'to':j,'length_m':length,'lanes':lanes,'speed_limit_m_s':length/2,
                    'free_flow_seconds':2,'storage_vehicles':max(1,int(lanes*length/rng.uniform(5.,8.))),
                    'phase_at_destination':0 if xx>x else 2 if xx<x else 1 if yy>y else 3})
    regions=[dict(agent_id=i,intersections=[2*i,2*i+1]) for i in range(size)]
    case=dict(name="Synthetic "+str(size)+"-region traffic control",completed_network=dict(coordinates=coords,edges=edges),
              agent_configuration=dict(agent_regions=regions,k_nearest_neighbors=min(2,size-1)),completed_periodic_green_seconds=12,
              control_parameters=dict(num_preset_phases=4,control_interval=10,phase_min_duration=5,phase_max_duration=25,yellow_duration=2,all_red_duration=1),
              traffic_flow=dict(simulation_duration=2650 if size>=64 else 80,origin_rate_multipliers=[rng.uniform(.8,1.2) for _ in coords],entry_rate_per_lane_per_second=.015 if size>=64 else .36))

    return dict(completed_learning=dict(seed=rng.randrange(1,999999),alpha=.1,gamma=.95,beta=2,
        training_episodes=2,evaluation_episodes=2),experimental_scenarios=[case]),{}

def generate(seed, scale="large"):
    """Reject homogeneous road samples before returning a network."""
    for attempt in range(64):
        draw = seed if not attempt else f"{seed}:road:{attempt}"
        d, arrays = _sample(draw, scale)
        network = d["experimental_scenarios"][0]["completed_network"]
        edges = network["edges"]
        phases = [set() for _ in network["coordinates"]]
        for edge in edges:
            phases[edge["to"]].add(edge["phase_at_destination"])
        if any(len(options) < 2 for options in phases):
            continue
        if (len({e["length_m"] for e in edges}) > 1
                and len({e["storage_vehicles"] for e in edges}) > 1):
            return d, arrays
    raise ValueError("Unable to sample heterogeneous road lengths and storage")


PROBLEM = "P0364"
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
