"""Exact regenerative policy improvement for discounted tank resets."""
import json
from fractions import Fraction as F
from pathlib import Path

out = Path(__file__).resolve().parent
j = json.loads((out/'instance.json').read_text())
C, k = j['capacity'],j['max_reset_interval_days']
gamma,cu,cr,p,q = (F(j[a]) for a in ('discount','purchase_per_unit','purge_per_unit','shortage_per_unit','age_cost_per_unit_per_day'))
law = [(int(w),F(n,j['eligible_days'])) for w,n in j['day_histogram'].items()]
grid = range(C+1)
lost = [sum(prob*max(w-y,0) for w,prob in law) for y in grid]
used = [sum(prob*min(w,y) for w,prob in law) for y in grid]

def sweep(seed):
    # At the mandatory reset, its unknown continuation value is seed.
    V = [cr*x+seed for x in grid]
    slope = [F(1)]*(C+1)
    policy = {k:[(1,None) for x in grid]}
    for age in reversed(range(k)):
        levels = [cu*y+p*lost[y]+q*age*used[y]+gamma*sum(prob*V[max(0,y-w)] for w,prob in law) for y in grid]
        slopes = [gamma*sum(prob*slope[max(0,y-w)] for w,prob in law) for y in grid]
        best = C
        keep = [None]*(C+1)
        for x in reversed(grid):
            if levels[x]<=levels[best]:
                best=x
            keep[x]=best
        if age==0:
            refill=keep[0]
            fresh,derivative=levels[refill],slopes[refill]
        actions=[]
        for x,y in enumerate(keep):
            if levels[y]-cu*x <= cr*x+seed:
                actions.append((0,y))
                V[x]=levels[y]-cu*x
                slope[x]=slopes[y]
            else:
                actions.append((1,None))
                V[x]=cr*x+seed
                slope[x]=F(1)
        policy[age]=actions
    return fresh, derivative, refill, policy

mean=sum(w*prob for w,prob in law)
seed=p*mean/(1-gamma)
for iteration in range(1,101):
    value,deriv,refill,policy=sweep(seed)
    if value == seed:
        break
    assert 0<=deriv<1
    seed=(value-deriv*seed)/(1-deriv)
else:
    raise ArithmeticError('regenerative policy iteration did not close')
policy={str(age):[[reset,refill if reset else y] for reset,y in policy[age]] for age in range(k+1)}
sol=dict(initial_value=str(seed),initial_cost=float(seed),fresh_fill=refill,
    improvement_steps=iteration,actions_by_age_and_opening_inventory=policy,
    action_encoding='[reset flag, volume after purchase], columns x=0,...,C. From a noninteger state one may purge and order fresh_fill as a feasible extension; the certificate is for the stated initial condition.')
(out/'solution.json').write_text(json.dumps(sol,separators=(',',':'))+'\n')
