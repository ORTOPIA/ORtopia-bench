from pathlib import Path
from fractions import Fraction as F
import hashlib,importlib.util,json,math,sys
ROOT=Path(__file__).resolve().parent
def module(name):
    p=ROOT/name;spec=importlib.util.spec_from_file_location('_validate_'+p.stem,p);m=importlib.util.module_from_spec(spec)
    sys.path.insert(0,str(ROOT))
    try:spec.loader.exec_module(m)
    finally:sys.path.remove(str(ROOT))
    return m
def check_large_routes(case,s):
    import numpy as np
    geo=module('geometry54.py')
    caps,ranks,den,unused,lam,eps=geo.star_inputs(case)
    n=len(caps);rate=int(caps.sum())-unused;worst=(n-case['server_profile']['reward_rotation'])%n
    submitted=s.get('attaining_admissible_online_policy',{})
    name=s.get('policy',submitted.get('name'))
    if name not in ('vanishing_exploration_adaptive_fcfs','adaptive_fcfs_vanishing_exploration','adaptive FCFS with fixed initial assignments and vanishing exploration'):
        return False
    def read(v,unit):
        if isinstance(v,list):
            if len(v)!=n:raise ValueError('Wrong route count')
            values=[F(str(y))*unit for y in v]
            if any(x.denominator!=1 or not 0<=x<2**32 for x in values):raise ValueError('Invalid flow')
            return np.asarray(values,dtype='<u4')
        return geo.read_flows(v,n,unit)
    routing=submitted.get('limiting_routing_probabilities',s.get('limiting_routing_probabilities'))
    flow=s.get('limiting_route_flows',s.get('auxiliary_lp',{}).get('optimal_flow'))
    if routing is None and flow is None:return False
    # Single-class route flows can be a 1 x J rational matrix; fluid
    # rates need not be multiples of the input capacities' common unit.
    if isinstance(flow,list) and len(flow)==1 and isinstance(flow[0],list):
        flow=flow[0]
    if isinstance(flow,list) and len(flow)==n and routing is None and not submitted and 'original_algorithm_1' not in s:
        rates=[F(str(y)) for y in flow]
        if sum(rates)!=lam or any(not 0<=x<=F(int(cap),den) for x,cap in zip(rates,caps)):
            return dict(passed=False,feasibility_passed=False,reason='Fluid flow conservation or capacity')
        value=sum(x*int(rank) for x,rank in zip(rates,ranks))/(n+1)
        upper=F(int(caps.astype(np.int64)@ranks)-unused*int(ranks[worst]),den*(n+1))
        if 'objective_value' in s and not math.isclose(s['objective_value'],float(value),rel_tol=1e-12,abs_tol=1e-12):return False
        if 'exact_long_run_expected_reward_rate' in s and F(s['exact_long_run_expected_reward_rate'])!=value:return False
        return dict(passed=True,feasibility_passed=True,optimality_checked=True,
                    optimality_passed=value==upper,optimality_scope='fluid_allocation',value=float(value))
    x=read(routing,rate) if routing is not None else read(flow,den)
    if flow is not None and not np.array_equal(x,read(flow,den)):return False
    if np.any(x>caps) or int(x.sum())!=rate:return False
    # Separate dual certificate for all channels. v is the smallest actual
    # reward. w_j=theta_j-v is dual feasible at every server.
    lower=int(x.astype(np.int64)@ranks)
    upper=int(caps.astype(np.int64)@ranks)-unused*int(ranks[worst])
    optimal = lower == upper
    value=F(lower,den*(n+1))
    if 'objective_value' in s and not math.isclose(s['objective_value'],float(value),rel_tol=1e-12,abs_tol=1e-12):return False
    if 'exact_long_run_expected_reward_rate' in s and F(s['exact_long_run_expected_reward_rate'])!=value:return False
    if 'iid' in submitted or submitted.get('true_payoffs_hidden_from_policy',True) is not True:return False
    if 'constraint_7_limit_by_type' in submitted:
        backlog = sum(F(int(load), den) / (eps + F(int(cap) - int(load), den))
                      for cap, load in zip(caps, x))
        if list(map(F,submitted['constraint_7_limit_by_type']))!=[backlog]:return False
    for branch,mode in (('original_algorithm_1','original'),('attaining_admissible_online_policy','adaptive')):
        expected=s.get(branch,{}).get('time_40_sample')
        if expected is not None and expected!=geo.star_trace(case,caps,ranks,den,unused,lam,eps,mode):return False
    return dict(passed=True, feasibility_passed=True, optimality_checked=True,
                optimality_passed=optimal, optimality_scope='fluid_allocation', value=float(value))


def check(instance_path,solution_path):
    try:
        i=Path(instance_path);raw=i.read_bytes();d=json.loads(raw);v=json.loads(Path(solution_path).read_bytes())
        s=v.get('decisions',v.get('decision_variables',v.get('solution',v)))
        if not isinstance(s,dict):return False
        if 'server_profile' in d:return check_large_routes(d,s)
        proof=module('inspect54.py').independently(d);label=s.get('policy',s.get('attaining_admissible_online_policy',{}).get('name'))
        if label not in ('adaptive_fcfs_vanishing_exploration','adaptive FCFS with fixed initial assignments and vanishing exploration'):return False
        flow=s.get('limiting_route_flows',s.get('auxiliary_lp',{}).get('optimal_flow'))
        x = list(map(F,flow))
        if len(x) != 4 or min(x) < 0 or [sum(x[:2]),sum(x[2:])] != d['lambda']:return False
        if any(x[j]+x[j+2] > d['mu'][j]-d['epsilon'] for j in range(2)):return False
        value = sum(q*r for q,r in zip(x,d['theta_numerator'])) / d['theta_denominator']
        return dict(passed=True, feasibility_passed=True, value=float(value), optimality_checked=True,
                    optimality_passed=value == F(proof['objective_rate']), optimality_scope='fluid_allocation')
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
