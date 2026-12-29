"""Exact present value for two alternating prices under exponential memory."""
from fractions import Fraction as F
def cycle_revenue(offers, ref, memory, disc, b, a, gain, loss):
    assert 0 <= memory < 1 and 0 <= disc < 1 and len(offers)==2
    p,q=map(F,offers)
    center=(memory*p+q)/(1+memory)
    actual=ref
    answer=0
    for j,y in enumerate([p,q]):
        r=actual
        weight=disc**j
        while (r-y)*(center-y)<0:
            e=gain if r>y else loss
            answer+=weight*y*(b-a*y+e*(r-y))
            r=center+memory**2*(r-center)
            weight*=disc**2
        e=gain if (r>y or r==y and center>y) else loss
        answer+=weight*y*((b-a*y+e*(center-y))/(1-disc**2)+e*(r-center)/(1-(disc*memory)**2))
        actual=memory*actual+(1-memory)*y
        center=memory*center+(1-memory)*y
    return answer

