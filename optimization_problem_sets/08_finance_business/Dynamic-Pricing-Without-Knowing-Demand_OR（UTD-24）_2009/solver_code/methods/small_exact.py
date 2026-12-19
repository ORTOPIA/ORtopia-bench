"""Enumerate nondominated expected-revenue pairs for a small finite instance in exact arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
from finite_model import PRICES,data

def exact_value(d):
    x,B,Q,J=data(d)
    @lru_cache(None)
    def frontier(t,k):
        if not k or t==len(B):return [(F(0),F(0))]
        no=frontier(t+1,k); yes=frontier(t+1,max(0,k-B[t])); values=set(no)
        for a in (0,1):
            earn=min(k,B[t])*PRICES[a]
            q0=Q[0][t][a];q1=Q[1][t][a]
            for n0,n1 in no:
                for y0,y1 in yes:
                    values.add(((1-q0)*n0+q0*(earn+y0),(1-q1)*n1+q1*(earn+y1)))
        kept=[];best=F(-1)
        for u,v in sorted(values,reverse=True):
            if v>best:kept.append((u,v)); best=v
        return kept
    pairs=frontier(0,x)
    value=max(min(r0/J[0],r1/J[1]) for r0,r1 in pairs)
    return 1-value,len(pairs)
