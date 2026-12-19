"""Run the primary positive-payment bilevel and verify both printed/case-study charging capacities."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from networkx import NetworkXUnfeasible
from coupled_dispatch import coupled
from verify_coupled import economic_and_grid
from alternate_optimal_schedule import assign
from power_night import network,unmasked
from power_night_check import check as verify_night

def solve(ip):
    d=json.loads(ip.read_bytes())
    i=d['metadata']['instance_id']
    from fleet_assignment import solve as solve_fleet
    fleet = solve_fleet(d,3600)
    if fleet['status'] != 'OPTIMAL':
        raise ValueError('The first-stage fleet has no certified optimum')
    successors=dict(fleet['selected_service_arcs'])
    chains=[]
    for first in fleet['selected_origin_trips']:
        chain=[first]
        while chain[-1] in successors:
            chain.append(successors[chain[-1]])
        chains.append({'chain':chain})
    d['transit_witness']={'chains':chains}
    # Preserve the first fleet optimum whenever its charging flow is feasible.
    # Seed 45 is the reproducible first alternative among equally small fleets.
    try:
        cert=coupled(d,ip,False)
    except NetworkXUnfeasible:
        original=d
        for offset in range(60):
            choices,clique=assign(original,(45+offset)%60)
            assert len(choices)==len(clique)
            d={**original,'transit_witness':{'chains':[{'chain':v} for v in choices]}}
            try:
                cert=coupled(d,ip,True)
                break
            except NetworkXUnfeasible:
                continue
        else:
            raise RuntimeError('No feasible charging flow found among the tested minimum-fleet schedules.')
    verify={name:economic_and_grid(d,cert,name) for name in ('individual_charging_relaxation','shared_charging')}
    cyclic={'actual_chains':cert['energy_chains'],'by_capacity':{}}
    fixed=F(cert['expected_external_load_pv_and_dr_cost']);certified={}
    for name in ('individual','shared','unmasked_individual'):
        p=unmasked(d) if name=='unmasked_individual' else network(d,name)
        if 'time_potential' in p:
            p['time_potential']={str(site):values for site,values in p['time_potential'].items()}
        p['market_and_follower_payment']=str(fixed+F(p['energy_cost']))
        cyclic['by_capacity'][name]=p
        certified[name]=verify_night(d,cyclic,name,p,cert)
    return dict(instance_id=i,status='certified_original_positive_payment_optima',
        objective={name:row['attained_economic_value'] for name,row in certified.items()},
        verified=verify,certificate=cert,cyclic_verified=certified,cyclic_certificate=cyclic)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(solve(a.instance),indent=2)+'\n','utf8')
