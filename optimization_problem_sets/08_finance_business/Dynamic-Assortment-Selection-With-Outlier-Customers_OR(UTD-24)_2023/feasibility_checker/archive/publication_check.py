from pathlib import Path
from fractions import Fraction as F
import hashlib,importlib.util,json,math,sys
ROOT=Path(__file__).resolve().parent
def check(instance_path,solution_path):
    try:
        i=Path(instance_path);raw=i.read_bytes();d=json.loads(raw);v=json.loads(Path(solution_path).read_bytes())
        s=v.get('decisions',v.get('decision_variables',v.get('solution',v)))
        if not isinstance(s,dict):return False
        from itertools import combinations
        n,k=d['N'],d['K']
        r=[F(z,1000) for z in d['revenue_thousandths']]
        if 'offers_all_periods_zero_based' in s and 'policy' not in s:
            chosen=s['offers_all_periods_zero_based']
            if any(isinstance(t,list) for t in chosen):
                if len(chosen)!=d['T'] or not all(line==chosen[0] for line in chosen):
                    return dict(passed=None,feasibility_passed=None,reason='Expected the same offer every period')
                chosen=chosen[0]
            # A literal constant assortment cannot inspect future observations.
        else:
            policy=s['policy']
            chosen=policy['offers_all_periods_zero_based']
            if policy.get('uses_public_fields')!=['revenue_thousandths','K']:return False
        if not isinstance(chosen,list) or len(chosen)>k or any(type(j)!=int for j in chosen):return False
        S=tuple(sorted(chosen))
        if len(set(S)) != len(S) or any(j < 0 or j >= n for j in S):return False
        if not (0<k<n and d['T']>0 and len(r)==n and 0<=d['epsilon_hundredths']<=d['epsilon_upper_hundredths']<100):return False
        # A constant offer is feasible independently of its regret. Only
        # certify zero regret if the public interval bounds prove dominance.
        certified = False
        if len(S) == k:
            lo,hi=F(11,20),F(19,20)
            pmin=min(r[j] for j in S);pmax=max(r[j] for j in S)
            other=max(r[j] for j in range(n) if j not in S)
            lower=pmin*k*lo/(1+k*lo);upper=pmax*k*hi/(1+k*hi)
            certified = pmin > upper and lo*(pmin-lower) > hi*(other-lower)
        if certified:
            if any(s.get(k) not in (None,0) or type(s.get(k)) is bool for k in ('objective','value','objective_value')):
                return dict(passed=False,feasibility_passed=True,objective_recomputed=0,objective_verified=False,
                            reason='Reported regret differs from zero')
            return dict(passed=True, feasibility_passed=True, value=0, objective_recomputed=0, optimality_passed=True,
                        optimality_checked=True, optimality_scope="uniform_dominance")
        claim = any(s.get(key) is not None for key in ("objective", "objective_value", "value"))
        return dict(passed=None if claim else True, feasibility_passed=True,
                    objective_verified=False, optimality_passed=None,
                    category="objective_unavailable", reason="Valid offer. Utilities are required to evaluate this policy.")
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
