"""Input-only generator. Seeded independently of the solver and output files."""
import random

def draw(rng,size):
    if not 1<=size<=50 and size<100:raise ValueError("Choose 1..50 disturbed events in the six-train case or at least 100 successive trains on the same metro line")
    S,J=10,6 if size<=50 else size
    disruptions=size if J==6 else min(40,J//8)
    run=[[rng.randint(75,115)]*J for _ in range(S-1)];run[4]=[300]*J
    dwell=[[rng.randint(22,32)]*J for _ in range(S)];dwell[0]=[22]*J;dwell[4]=[42]*J;dwell[9]=[42]*J
    initial=[20]
    for j in range(1,J):initial.append(initial[-1]+(270 if j==2 else rng.randint(282,310)))
    dep=[];arrival=initial[:]
    for s in range(S):
        dep.append([a+b for a,b in zip(arrival,dwell[s])])
        if s<S-1:arrival=[a+b for a,b in zip(dep[-1],run[s])]
    # Final station allows total alighting. Interchange dwell allows turnover.
    rates=[[rng.uniform(.1,.65) if s not in (4,9) else 0. for j in range(J)] for s in range(S)]
    for s in (0,1,2,3):
        rates[s][0]=rng.uniform(1.58,1.72)
    alight=[[0 if s in (0,5) else 1 if s in (4,9) else .18 for j in range(J)] for s in range(S)]
    wr=[[0]*J for _ in run];wg=[[0]*J for _ in dwell]
    for index in rng.sample(range((2*S-1)*J),disruptions):
        s,j=divmod(index,J)
        if s<S-1:wr[s][j]=rng.randint(2,10)
        else:wg[s-S+1][j]=rng.randint(1,8)
    levels=[]
    for s in range(S-1):
        levels.append(dict(lower_time=[0,run[s][0]-5,run[s][0]+8],traction_kwh_per_tonne=[.12,.08,.055],
            braking_kwh_per_tonne=[.09,.055,.04],acceleration_seconds=[15,12,10],deceleration_seconds=[12,10,8]))
    d=dict(run_plan=run,dwell_plan=dwell,departure_plan=dep,initial_arrivals=initial,previous_departures=[a[0]-300 for a in dep],
        run_disturbance=wr,dwell_disturbance=wg,arrival_rates=rates,alighting_rates=alight,capacity=1200,min_headway=270,
        planned_headway=300,min_dwell=20,door_seconds=3,boarding_seconds_per_passenger=.03,running_levels=levels,empty_mass_tonnes=200,
        passenger_mass_tonnes=.075,rho1=.7,rho2_kwh_per_second=500/3600,charge_efficiency=.9,discharge_efficiency=.9,
        storage_capacity_kwh=500,initial_storage_kwh=250,auxiliary_kw=50,passenger_auxiliary_kw=.11,weights=[.8,1,1,1.5,10,.5])
    if J>6:d["operating_trains"]=J
    return d

def generate(seed, scale="large"):
    return draw(random.Random(seed),dict(small=3,medium=14,large=317)[scale]),{}


PROBLEM = "P0360"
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
