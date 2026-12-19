"""P0499 registered large-instance feasibility checks."""

from fractions import Fraction as Q

DEN=1048576

def value(d,prices,transient):
    u=Q(d['upper_price']);r=Q(d['initial_reference']);a=Q(d['memory']);g=Q(d['discount'])
    B,A,G,L=(Q(d[k]) for k in ('demand_intercept','base_slope','gain_slope','loss_slope'))
    if not prices or len(prices)>80 or len(transient)>160 or not all(type(t)==int and 0<=t<=DEN for t in prices+transient):
        raise ValueError('Invalid infinite feasible price schedule')
    answer=Q(0)
    for j,t in enumerate(transient):
        p=u*t/DEN;answer+=g**j*max(p*(B-(A+e)*p+e*r) for e in (G,L));r=a*r+(1-a)*p
    start=r;pp=[t*u/DEN for t in prices];n=len(pp)
    fixed=(1-a)*sum(p*a**(n-1-j) for j,p in enumerate(pp))/(1-a**n)
    persistent=fixed;deviation=start-fixed;repeat=g**n
    for j,p in enumerate(pp):
        # The discounted sum of max(gain revenue,loss revenue) over repetitions
        # is at least the maximum of the two discounted infinite affine sums.
        earnings=[p*(B-(A+e)*p+e*persistent)/(1-repeat)+p*e*deviation/(1-(g*a)**n) for e in (G,L)]
        answer+=g**(len(transient)+j)*max(earnings);deviation*=a;persistent=a*persistent+(1-a)*p
    return answer
