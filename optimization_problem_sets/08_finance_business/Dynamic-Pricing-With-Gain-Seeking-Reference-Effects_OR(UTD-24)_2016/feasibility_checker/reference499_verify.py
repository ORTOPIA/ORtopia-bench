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
    return answer + g**len(transient) * cycle_revenue(
        [t*u/DEN for t in prices], r, a, g, B, A, G, L)


def cycle_revenue(prices, reference, memory, discount, intercept, slope, gain, loss):
    """Sum the infinite discounted price path, including switches of revenue branch."""
    n = len(prices)
    decay, repeat = memory**n, discount**n
    if not (0 <= memory < 1 and 0 <= discount < 1):
        raise ValueError("Noncontracting price dynamics")
    fixed = (1-memory) * sum(p*memory**(n-j-1) for j,p in enumerate(prices)) / (1-decay)
    deviation = reference - fixed
    total = Q(0)
    for j, price in enumerate(prices):
        # At this phase of cycle k the reference is fixed + deviation*decay**k.
        # The two affine revenues can cross at most once along this sequence.
        delta, weight = deviation, discount**j
        base = price * (intercept - slope*price)
        gap = fixed - price
        while gap * (gap + delta) < 0:
            total += weight * (base + max(gain*(gap+delta), loss*(gap+delta))*price)
            delta *= decay
            weight *= repeat
        total += weight * (base/(1-repeat) + price*max(
            e*(gap/(1-repeat) + delta/(1-repeat*decay)) for e in (gain, loss)))
        deviation *= memory
        fixed = memory*fixed + (1-memory)*price
    return total
