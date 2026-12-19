"""P0466 registered large-instance feasibility checks."""

from fractions import Fraction as F
import math

TICKS=2**18

MONEY=2**18

WEIGHT=2**54

def require(ok):
    if not ok:raise ValueError('Price certificate audit failed')

def quote(d, tick):
    require(1 <= tick <= TICKS)
    z = F(tick, TICKS)
    q = d['quantile_prices']
    j = min(int(z * (len(q) - 1)), len(q) - 2)
    fraction = z * (len(q) - 1) - j
    return (z, (1 - fraction) * q[j] + fraction * q[j + 1])

def poisson(mean,radius):
    a,b=mean.numerator,mean.denominator;mode=a//b;width=radius*(math.isqrt(mode+1)+1)+3
    left=max(0,mode-width);right=mode+width;low=[WEIGHT];upp=[WEIGHT]
    for j in range(mode,left,-1):
        low.append(low[-1]*j*b//a);upp.append(-(-upp[-1]*j*b//a))
    low.reverse();upp.reverse()
    for j in range(mode+1,right+1):
        low.append(low[-1]*a//(j*b));upp.append(-(-upp[-1]*a//(j*b)))
    first_bound=F(0)
    if left:
        wnext=F(upp[0]*left*b,a);first_bound=wnext/(1-F((left-1)*b,a))
    wnext=F(upp[-1]*a,(right+1)*b);last_bound=wnext/(1-F(a,(right+2)*b))
    return left,low,sum(upp)+math.ceil(first_bound)+math.ceil(last_bound)
