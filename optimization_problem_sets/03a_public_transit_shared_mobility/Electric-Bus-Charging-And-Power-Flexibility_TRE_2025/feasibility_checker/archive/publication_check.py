"""Independently replay the fleet, equilibrium, SOC, continuous dual and feeder conditions."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from verify_coupled import economic_and_grid
from power_night_check import check as check_night

def check(instance_path,solution_path):
    raw=Path(instance_path).read_bytes()
    d=json.loads(raw)
    s=json.loads(Path(solution_path).read_bytes())
    c=s['certificate']
    y=s['cyclic_certificate']
    if (s['status']!='certified_original_positive_payment_optima'
            or c['input_sha256']!=hashlib.sha256(raw).hexdigest()
            or d['metadata']['instance_id']!=s['instance_id']
            or c['energy_chains']!=y['actual_chains']):
        raise ValueError('Instance identity, fleet or branch status mismatch')
    independent={name:economic_and_grid(d,c,name) for name in ('individual_charging_relaxation','shared_charging')}
    if independent!=s['verified']:
        raise ValueError('Economic or network certificate mismatch')
    for name,value in independent.items():
        base=Fraction(value['global_value_original_positive_payment'])-Fraction(c[name]['cost'])
        if base!=Fraction(c['expected_external_load_pv_and_dr_cost']):
            raise ValueError('Incorrect scenario-weighted grid and follower payments')
    # Validate every reported finite-day alternative against its proved economic value.
    lo=Fraction(independent['individual_charging_relaxation']['global_value_original_positive_payment'])
    hi=Fraction(independent['shared_charging']['global_value_original_positive_payment'])
    lower=d['apdn']['voltage_min_magnitude_pu'];upper=d['apdn']['voltage_max_magnitude_pu']
    vmin,vmax=Fraction(lower)**2,Fraction(upper)**2
    v=c['upper_voltage_and_cones']; floor=Fraction(v['minimum_squared_voltage'])
    shared_grid=independent['shared_charging']
    if not (Fraction(v['physical_lower'])==vmin<=floor<=Fraction(shared_grid['min_squared_voltage_bound'])
            and Fraction(v['physical_upper'])==vmax
            and Fraction(v['squared_current_each_branch'])==shared_grid['uniform_squared_current']
            and 0<Fraction(v['minimum_cone_slack'])<=Fraction(shared_grid['min_cone_slack'])
            and Fraction(v['minimum_positive_prefix_drop'])>=0):
        raise ValueError('Unsupported finite-day voltage construction')
    w=len(d['apdn']['nodes'])*len(d['electric_bus']['time_minutes'])*d['apdn']['voltage_penalty']
    items=[('coupled_second_stage_market_plus_payment',{'global_lower':lo,'feasible_upper':hi,'absolute_gap':hi-lo}),
           ('with_shared_station_nameplates',{'global_lower':hi,'achieved':hi,'gap':0}),
           ('penalty_if_positive_part',{'lower':lo,'upper':hi,'physical_violation':0}),
           ('if_signed_voltage_slack_is_allowed',{'global_lower':lo-w*(vmax-vmin),'feasible_upper':hi-w*(floor-vmin)})]
    for section,values in items:
        if any(Fraction(c[section][field])!=want for field,want in values.items()):
            raise ValueError('Unsupported finite-day '+section)
    checked={name:check_night(d,y,name,y['by_capacity'][name],c) for name in ('individual','shared','unmasked_individual')}
    if checked!=s['cyclic_verified'] or s['objective']!={k:r['attained_economic_value'] for k,r in checked.items()}:
        raise ValueError('Cyclic bounds, signed slack or reported values differ')
    costs = {key: row['attained_economic_value'] for key, row in checked.items()}
    return {'passed': True, 'fleet_size': independent['shared_charging']['fleet_size'],
            'branch_objectives': costs, 'verified_components': costs}
