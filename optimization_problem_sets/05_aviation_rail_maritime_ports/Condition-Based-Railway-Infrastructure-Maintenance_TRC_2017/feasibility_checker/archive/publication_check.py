"""Certify all three optimization levels and the two measured-day transitions."""
import json
from pathlib import Path
from check_solution import check as verify

def check(instance_path,solution_path):
    d=json.loads(Path(instance_path).read_bytes())
    s=json.loads(Path(solution_path).read_bytes())
    if s['status']=='completed':
        if d.get('layout')=='indexed_single_track':return verify(d,s)
        # In an execution with no present interventions there are no slot
        # or cluster decisions. Verify the entire high-level sequence.
        from check_solution import certify_high
        from fractions import Fraction as F
        if (s['instance_id']!=d['metadata']['instance_id'] or len(s['days'])!=s['completed_days']
            or s['completed_days']!=d['execution_days'] or s['lower_call_count']):
            raise ValueError('Execution length or unsupported lower calls')
        units=d['physical_track']['units']
        vals=[F(u['initial_severity']) for u in units]
        def mean():
            return [sum(x for x,u in zip(vals,units) if u['component']==j)/sum(u['component']==j for u in units)
                    for j in range(d['components'])]
        checks=[]
        for k,row in enumerate(s['days']):
            if (row['day']!=k or row['due_components'] or row['treated_units'] or row['lower_calls']
                or 0 in row['actions'] or row['actions']!=row['times'] or list(map(F,row['state']))!=mean()):
                raise ValueError('Measured state or nonempty lower-level plan')
            checks.append(certify_high(d,mean(),dict(actions=row['actions'],
                                                   joint_mass=row['success_probability'],feasible=True),explicit_trace=True))
            vals=[x+d['slow_increment'][u['component']] for u,x in zip(units,vals)]
            if list(map(F,row['next_state']))!=mean():raise ValueError('Measured transition')
        mismatches=[(day['objective'],chk['objective']) for day,chk in zip(s['days'],checks)
                    if F(day['objective'])!=F(chk['objective'])]
        if mismatches:
            return dict(passed=False,feasibility_passed=True,objective_verified=False,checks=checks,
                        reason=f'Reported and verified day costs differ: {mismatches}')
        return dict(passed=True,feasibility_passed=True,checks=checks)
    if s['status']!='certified_two_day_source_execution':
        raise ValueError('Unexpected hierarchy execution status')
    report=verify(d,s)
    if s['lower_call_count']!=sum('low' in day for day in s['days']):
        raise ValueError('Inconsistent lower-level operation count')
    return report
