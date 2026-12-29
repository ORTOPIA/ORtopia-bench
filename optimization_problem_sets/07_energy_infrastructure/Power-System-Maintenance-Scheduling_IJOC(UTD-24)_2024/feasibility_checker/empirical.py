"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0214-EDP-WIND-FARM1-2017') != 'P0214-EDP-WIND-FARM1-2017':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F


def verify(x,d):
    # Source-defined exact reliability cuts use independent unit failures.
    # The cost scenarios use a simultaneous-window mixture. In this frozen
    # instance both yield identical accept/reject classifications. Retain
    # the original calculation below as a second necessary check.
    assert x['rho_generators']==x['rho_lines']==0
    assert x['line_ids']==x['unmaintained_ids']==[]
    assert x['retained_cover_pool']==x['retained_optimality_pool']==[]
    if 'theta' in d:
        assert set(d)=={'assignment','theta'}
        t=d['theta']
        assert len(t)==len(x['scenarios']) and all(type(v) in (int,float) and math.isfinite(v) and v>=x['recourse_lower_bounds'] for v in t)
        # All scenario lower bounds happen to be the same here. The scalar
        # packet expands into that many identical theta entries.
        base=verify_original(x,dict(assignment=d['assignment'],theta_all_scenarios=x['recourse_lower_bounds']))
        correction=sum((F(str(v))-x['recourse_lower_bounds'])*row[-1]for v,row in zip(t,x['scenarios']))
        val=base+correction/x['scenario_mass_denominator']
    else:
        val=verify_original(x,d)
    days=[min(x['periods'],d['assignment'][u]) for u in x['units']]
    denominator=x['risk_denominator']
    exact=math.prod(denominator-row[t-1] for t,row in zip(days,x['unit_day_failure_numerators']))
    assert F(exact,denominator**len(days))>=F(*x['zero_failure_target'])
    return val

def verify_original(x, d):
    a = d['assignment']
    horizon = x['periods']
    units = x['units']
    assert set(a) == set(units)
    assert all((type(t) == int and 1 <= t <= x['defer'] for t in a.values()))
    assert d['theta_all_scenarios'] >= x['recourse_lower_bounds']
    planned, forced = x['intervention_costs']
    survived = total = 0
    for row in x['scenarios']:
        mass = row[-1]
        failures = [day <= min(a[u], horizon) for u, day in zip(units, row)]
        if not any(failures):
            survived += mass
        total += mass * sum((forced if fail else planned if a[u] <= horizon else 0 for u, fail in zip(units, failures)))
    den = x['scenario_mass_denominator']
    assert F(survived, den) >= F(*x['zero_failure_target'])
    return F(total, den) + d['theta_all_scenarios']
