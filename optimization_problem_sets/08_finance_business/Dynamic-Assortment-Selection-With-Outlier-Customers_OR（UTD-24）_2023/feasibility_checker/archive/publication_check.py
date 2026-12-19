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
        policy=s['policy']
        chosen=policy['offers_all_periods_zero_based']
        if policy.get('uses_public_fields')!=['revenue_thousandths','K']:return False
        if not isinstance(chosen,list) or len(chosen)!=k or any(type(j)!=int for j in chosen):return False
        S=tuple(sorted(chosen))
        if S!=tuple(sorted(sorted(range(n),key=lambda j:(-r[j],j))[:k])):return False
        if not (0<k<n and d['T']>0 and len(r)==n and 0<=d['epsilon_hundredths']<=d['epsilon_upper_hundredths']<100):return False
        # R(S) lies in [lower,upper] for every member of the utility box.
        # At that revenue, every selected v_i(r_i-R) is positive, and exceeds
        # each unselected term (the worst exchange gap is at lower).
        # Hence no subset of size <= K can improve the fractional objective.
        lo,hi=F(11,20),F(19,20)
        pmin=min(r[j] for j in S);pmax=max(r[j] for j in S)
        other=max(r[j] for j in range(n) if j not in S)
        lower=pmin*k*lo/(1+k*lo);upper=pmax*k*hi/(1+k*hi)
        if pmin<=upper or lo*(pmin-lower)<=hi*(other-lower):return False
        return F(str(s['objective_value']))==0
    except (AssertionError,KeyError,TypeError,ValueError,IndexError,ArithmeticError,OSError,AttributeError):
        return False
