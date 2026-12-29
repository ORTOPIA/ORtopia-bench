"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'IV-04') != 'IV-04':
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

def verify(c, s):
    assert type(s['staff']) in (int,float) and math.isfinite(s['staff']) and s['staff'] >= 0
    assert s['policy'] == 'Serve min(population, staffing) at all times.'
    assert F(c['mu_per_min'])>0 and F(c['gamma_per_min'])>0
    return full_cost(c,s['staff'])

def transient(c, staff, count):
    """Uniformize birth-death dynamics. A blocked arrival at the remote boundary
    matters only if at least N actual arrivals occurred; count is at most 55."""
    mu,gamma=map(lambda s:float(F(s)),(c['mu_per_min'],c['gamma_per_min']))
    T=c['minutes']
    assert 0<mu<1 and 0<gamma<1 and T==30 and 0<=count<=55
    N=200
    birth=count/T
    death=[min(i,staff)*mu+max(i-staff,0)*gamma for i in range(N+1)]
    rate=birth+death[-1]
    x=rate*T
    assert 0<x<2200
    up=birth/rate
    down=[d/rate for d in death]
    stay=[1-v-up for v in down]
    stay[-1]+=up
    reward=[gamma*max(i-staff,0)/rate for i in range(N+1)]
    prob=[1.]+[0.]*N
    poisson=math.exp(-x)
    value=0.
    result=0.
    # At most one abandonment per embedded step. Bound the omitted reward by
    # E[K 1(K>k)] for Poisson K, using a geometric tail once k>x.
    for k in range(1,3000):
        value+=math.fsum(a*b for a,b in zip(prob,reward))
        poisson=math.exp(-x+k*math.log(x)-math.lgamma(k+1))
        result+=poisson*value
        if k>x and x*poisson/(1-x/(k+1))<1e-14:
            return result
        prob=([prob[0]*stay[0]+prob[1]*down[1]]+
              [prob[i-1]*up+prob[i]*stay[i]+prob[i+1]*down[i+1] for i in range(1,N)]+
              [prob[N-1]*up+prob[N]*stay[N]])
    raise ArithmeticError('Poisson sum did not converge')

def full_cost(c,staff):
    assert 0<=staff<=100000000
    values=list(c['arrival_counts_by_day'].values())
    costs={n:transient(c,staff,n)for n in sorted(set(values))}
    return float(F(c['staff_cost']))*staff+float(F(c['loss_per_abandon']))*math.fsum(costs[n]for n in values)/len(values)

